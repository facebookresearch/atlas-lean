/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image

/-!
# Temporal projection and union need not preserve coalescing

Rows pair a payload with a nonempty half-open interval of natural-number times (`Row`), a finite
set of rows is coalesced when rows with equal payloads have intervals that neither overlap nor
meet (`Coalesced`), and `project` maps the payloads. The theorem
`project_and_union_can_destroy_coalescing` gives coalesced inputs whose projection, or union, is not
coalesced.

## References

* [M. H. Böhlen, R. T. Snodgrass and M. D. Soo, *Coalescing in Temporal Databases*, Proceedings
  of the 22nd VLDB Conference, 1996, pp. 180–191 (Section 3, p. 182, Section 4.1, pp. 182–183,
  and Theorem 4.1, p. 183)][bohlen1996coalescing]
-/

@[expose] public section

namespace Cslib.Databases.TemporalCoalescing

/-- **Temporal row.** For a type $\alpha$ of payloads, a row is a pair $(u, [a, b))$ of a payload
$u \in \alpha$ and a nonempty half-open interval $[a, b) = \{t \in \mathbb{N} : a \le t < b\}$ of
natural-number times, with $a < b$.

Source: [M. H. Böhlen, R. T. Snodgrass and M. D. Soo, *Coalescing in Temporal Databases*,
Proceedings of the 22nd VLDB Conference, 1996, pp. 180–191 (Section 3,
p. 182)][bohlen1996coalescing], for the half-open period timestamps; the natural-number times are
derived here. -/
abbrev Row (α : Type*) := α × {p : ℕ × ℕ // p.1 < p.2}

/-- **Coalesced set of rows.** Let $\alpha$ be a type of payloads. A finite set $r$ of rows
$(u, [a, b))$, each a payload $u \in \alpha$ with a nonempty half-open interval $[a, b)$ of natural
numbers, is coalesced if any two distinct rows $(u, [a, b))$ and $(u', [a', b'))$ of $r$ with
$u = u'$ satisfy $b < a'$ or $b' < a$: their intervals neither overlap nor meet, where $[a, b)$
meets $[a', b')$ when $b = a'$.

Source: [M. H. Böhlen, R. T. Snodgrass and M. D. Soo, *Coalescing in Temporal Databases*,
Proceedings of the 22nd VLDB Conference, 1996, pp. 180–191 (Section 3,
p. 182)][bohlen1996coalescing]; the natural-number times are derived here. -/
def Coalesced {α : Type*} (r : Finset (Row α)) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, x ≠ y → x.1 = y.1 →
    x.2.val.2 < y.2.val.1 ∨ y.2.val.2 < x.2.val.1

/-- **Temporal projection of rows.** Let $\alpha$ and $\beta$ be types of payloads, $\beta$ with
decidable equality, and $f \colon \alpha \to \beta$. For a finite set $r$ of rows $(u, [a, b))$,
each a payload $u \in \alpha$ with a nonempty half-open interval $[a, b)$ of natural numbers, the
projection of $r$ along $f$ is the finite set $\{(f(u), [a, b)) : (u, [a, b)) \in r\}$: each
payload is mapped by $f$, each interval is kept, and equal rows are merged.

Source: [M. H. Böhlen, R. T. Snodgrass and M. D. Soo, *Coalescing in Temporal Databases*,
Proceedings of the 22nd VLDB Conference, 1996, pp. 180–191 (Section 4.1,
pp. 182–183)][bohlen1996coalescing], for the valid-time counterparts of the relational operators,
with the projection computed as in the proof of Theorem 4.1 (p. 183); the natural-number times are
derived here. -/
def project {α β : Type*} [DecidableEq β] (f : α → β) (r : Finset (Row α)) :
    Finset (Row β) :=
  r.image fun x => (f x.1, x.2)

private def early : {p : ℕ × ℕ // p.1 < p.2} := ⟨(0, 1), by decide⟩
private def late : {p : ℕ × ℕ // p.1 < p.2} := ⟨(1, 2), by decide⟩

/-- **Temporal projection and union can break coalescing.** A row is a pair $(u, [a, b))$ of a
payload $u$ and a nonempty half-open interval $[a, b)$ of natural numbers, and a finite set of rows
is coalesced when any two distinct rows $(u, [a, b))$ and $(u, [a', b'))$ with equal payloads
satisfy $b < a'$ or $b' < a$. Write $\mathbb{B} = \{\mathrm{false}, \mathrm{true}\}$ for the
Booleans.
1. Some coalesced finite set of rows with payloads in $\mathbb{B} \times \mathbb{B}$ has a
   projection along the first coordinate map $(u_1, u_2) \mapsto u_1$, the set of rows
   $(u_1, [a, b))$ for its rows $((u_1, u_2), [a, b))$, that is not coalesced.
2. Some two coalesced finite sets of rows with payloads in $\mathbb{B}$ have a union that is not
   coalesced.

Source: [M. H. Böhlen, R. T. Snodgrass and M. D. Soo, *Coalescing in Temporal Databases*,
Proceedings of the 22nd VLDB Conference, 1996, pp. 180–191 (Theorem 4.1 and its proof,
p. 183)][bohlen1996coalescing], for the temporal projection and union operators, whose proof uses
rows with equal payloads and meeting periods, as here; the natural-number times and the Boolean
payloads of the witnesses are derived here. -/
theorem project_and_union_can_destroy_coalescing :
    (∃ r : Finset (Row (Bool × Bool)), Coalesced r ∧ ¬ Coalesced (project Prod.fst r)) ∧
      ∃ r s : Finset (Row Bool), Coalesced r ∧ Coalesced s ∧ ¬ Coalesced (r ∪ s) := by
  constructor
  · refine ⟨{((false, false), early), ((false, true), late)}, ?_, ?_⟩
    · unfold Coalesced
      decide
    · unfold Coalesced project
      decide
  · refine ⟨{(false, early)}, {(false, late)}, ?_, ?_, ?_⟩
    · unfold Coalesced
      decide
    · unfold Coalesced
      decide
    · unfold Coalesced
      decide

end Cslib.Databases.TemporalCoalescing
