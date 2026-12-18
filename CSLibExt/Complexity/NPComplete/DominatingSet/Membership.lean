/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
public import CSLibExt.Computability.CookLevin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith

/-!
# DOMINATING SET is in NP

A certificate for an instance `(n, E, K)` gives every edge `(u, v)` of `E`, in order, a pair
`(a, b)`: the colors of `u` and `v`. In the intended certificate a vertex of the dominating set
`S` has itself as color, and a vertex outside `S` has a neighbor in `S` as color. The check
`Verification.ok` asks that there are as many color pairs as edges; that every edge has distinct
endpoints below `n`, gives `v` the color `v` when it gives `u` the color `v`, and gives `u` the
color `u` when it gives `v` the color `u`; that every two edges are neither equal nor reversed
and give equal endpoints equal colors (the check `GraphColoring.Verification.allPairs` of the
GRAPH COLORING verifier); and that `n ≤ K + T`, where `T` counts the links, the edges at which an
endpoint has the other endpoint as color. The vertex count and the bound are only compared, never
unrolled, so the certificate stays small when `n` is large and most vertices are isolated.

* `Verification.sound` and `Verification.complete`: a passing certificate gives a well-formed
  instance and a dominating set of at most `K` vertices (the vertices below `n` that are not the
  linked endpoint of a link), and a well-formed instance with such a set has a passing
  certificate whose colors are endpoints of edges.
* `Verification.dominatingSetDec_iff`: DOMINATING SET accepts `x` exactly when some witness of
  length at most `15 (|x| + 1)²` passes `Verification.dsCheck`, the check on bit strings.
* `Verification.isPolyTime_dsCheck`: the check on bit strings is polynomial-time. Its machine,
  private to this module, decodes the instance and the witness as the GRAPH COLORING verifier
  does and runs a check phase that counts the links in binary on the stack holding `K`.
* `dominatingSet_mem_NP`: DOMINATING SET is in NP.

The machine reuses the stacks, bit-stack primitives, register files, list recursions and decoding
embeddings of `CSLibExt.Complexity.NPComplete.GraphColoring.Membership`. Its check phase adapts
that module's check phase (the tests on one record, the counter and the final comparison are
new), and its increment follows the private increment of
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`; on numbers it is the carry-one case
of the public `Cslib.Complexity.Karp.SSVerify.incB`, whose module this one does not import.
-/

@[expose] public section

/-!
## DOMINATING SET: a sparse certificate check

A certificate for an instance `(n, E, K)` gives the `j`-th edge `(u, v)` of `E` the colors
`(a, b)` of its endpoints. Writing `r = (u, v, a, b)` for the records, the check `ok` asks that
there are as many color pairs as edges; that every record has `u, v < n` and `u ≠ v`, gives `v`
the color `v` when it gives `u` the color `v`, and gives `u` the color `u` when it gives `v` the
color `u` (`single`); that every two records at different positions satisfy
`GraphColoring.Verification.pairOk` (they are not the same edge, not reversed edges, and equal
endpoints get equal colors); and that `n ≤ K + T`, where `T` counts the link records, those with
`a = v` or `b = u` (`link`).

* `sound`: a passing certificate gives a well-formed instance and a dominating set of at most
  `K` vertices, the vertices below `n` other than the linked endpoints (`linked`) of the link
  records. A linked endpoint has the other endpoint of its record as color, and that vertex has
  itself as color, so it is not a linked endpoint; distinct link records have distinct linked
  endpoints.
* `complete`: a well-formed instance with a dominating set `S` of at most `K` vertices has a
  passing certificate, in which a vertex of `S` has itself as color and a vertex outside `S` a
  neighbor in `S`. Every vertex outside `S` is the linked endpoint of the record of the edge to
  that neighbor, so `T` is at least `n - |S|`.
* `dominatingSetDec_iff`: DOMINATING SET accepts `x` exactly when some witness of length at most
  `15 (|x| + 1)²` passes `dsCheck`, the check on decoded bit strings.
* `dominatingSetDec_mem_NP_of_isPolyTime`: membership in NP follows from polynomial-time
  computability of `dsCheck`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff pairOk_of_mem map_recs mem_es recs_map
    encoded_pairs_length colorOf)

/-- **Check of one record of a DOMINATING SET certificate.** A certificate for an instance
$(n, E, K)$ of DOMINATING SET gives each edge $(u, v)$ of $E$ a pair $(a, b)$ of natural numbers,
read as the colors of $u$ and of $v$; the record of the edge is $(u, v, a, b)$. For a natural number
$n$, the check of a record $(u, v, a, b)$ holds exactly when $u < n$, $v < n$, $u \ne v$, $b = v$
whenever $a = v$, and $a = u$ whenever $b = u$.

Source: derived here. -/
def single (n : ℕ) (r : Rec) : Bool :=
  decide (r.1 < n) && decide (r.2.1 < n) && r.1 != r.2.1 &&
    (if r.2.2.1 == r.2.1 then r.2.2.2 == r.2.1 else r.2.2.2 != r.1 || r.2.2.1 == r.1)

/-- **Link record of a DOMINATING SET certificate.** A certificate for an instance $(n, E, K)$ of
DOMINATING SET gives each edge $(u, v)$ of $E$ a pair $(a, b)$ of natural numbers, read as the
colors of $u$ and of $v$; the record of the edge is $(u, v, a, b)$. A record $(u, v, a, b)$ is a
link when $a = v$ or $b = u$, that is, when an endpoint has the other endpoint as color.

Source: derived here. -/
def link (r : Rec) : Bool := r.2.2.1 == r.2.1 || r.2.2.2 == r.1

/-- The linked endpoint of a record `(u, v, a, b)`: `u` when the color `a` of `u` is `v`, and `v`
otherwise. For a link record it is an endpoint whose color is the other endpoint. -/
private def linked (r : Rec) : ℕ := if r.2.2.1 = r.2.1 then r.1 else r.2.1

/-- **Certificate check for DOMINATING SET.** An instance of DOMINATING SET is a triple $(n, E, K)$
of a natural number $n$, a finite list $E = (e_1, \dots, e_m)$ of pairs of natural numbers, the
edges, and a natural number $K$, the bound. A certificate is a finite list $C = (c_1, \dots, c_k)$
of pairs of natural numbers. For $i \le \min(m, k)$, with $e_i = (u_i, v_i)$ and $c_i = (a_i, b_i)$,
the record of the $i$-th edge is $(u_i, v_i, a_i, b_i)$, and $a_i$ and $b_i$ are read as the colors
of $u_i$ and of $v_i$. The certificate passes the check for $(n, E, K)$ exactly when:

* $k = m$;
* every record $(u, v, a, b)$ has $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and
  $a = u$ whenever $b = u$;
* any two records $(u, v, a, b)$ and $(u', v', a', b')$ at different positions have
  $(u, v) \ne (u', v')$ and $(u, v) \ne (v', u')$, and give equal endpoints equal colors: $a = a'$
  when $u = u'$, $a = b'$ when $u = v'$, $b = a'$ when $v = u'$, and $b = b'$ when $v = v'$;
* $n \le K + T$, where $T$ is the number of link records, the records $(u, v, a, b)$ with $a = v$
  or $b = u$.

Source: derived here. -/
def ok (n K : ℕ) (es cs : List (ℕ × ℕ)) : Bool :=
  es.length == cs.length && (recs es cs).all (single n) && allPairs (recs es cs) &&
    decide (n ≤ K + (recs es cs).countP link)

/-- **Certificate verifier for DOMINATING SET.** For bit strings $x$ and $w$, the verifier accepts
$(x, w)$ exactly when the canonical bitstring decoder reads from $x$ an instance $(n, E, K)$ of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, reads from $w$ a finite list $C$ of pairs of natural numbers, and $C$ passes
the certificate check for $(n, E, K)$. That check asks that $C$ give each edge $(u, v)$ of $E$, in
order, one pair $(a, b)$, read as the colors of $u$ and of $v$; that every edge have $u < n$,
$v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$ whenever $b = u$; that no two edges
be equal or reversed, and that equal endpoints get equal colors; and that $n \le K + T$, where $T$
is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
def dsCheck (x w : List Bool) : Bool :=
  match bitDecode (α := DominatingSetInstance) x, bitDecode (α := List (ℕ × ℕ)) w with
  | some (n, es, K), some cs => ok n K es cs
  | _, _ => false

/-! ### Basic facts -/

theorem single_iff (n : ℕ) (r : Rec) : single n r = true ↔
    r.1 < n ∧ r.2.1 < n ∧ r.1 ≠ r.2.1 ∧ (r.2.2.1 = r.2.1 → r.2.2.2 = r.2.1) ∧
      (r.2.2.2 = r.1 → r.2.2.1 = r.1) := by
  by_cases h : r.2.2.1 = r.2.1
  · simp only [single, h, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, beq_iff_eq, true_implies]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨h₁, h₂, h₃, h₄, fun h₅ => absurd (h₄.symm.trans h₅) (Ne.symm h₃)⟩
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  · have h' : (r.2.2.1 == r.2.1) = false := by simpa using h
    simp only [single, h', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq, h, false_implies, true_and]
    tauto

/-- On records with distinct endpoints that pass `allPairs`, `colorOf` gives every endpoint the
color its record gives it. -/
private theorem colorOf_rec {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) : colorOf rs r.1 = r.2.2.1 ∧ colorOf rs r.2.1 = r.2.2.2 := by
  have huv := hs r hr
  constructor
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.1 || r'.2.1 == r.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.1 h₁
        · exact hpo.2.2.2.2.1 (hq.resolve_left h₁)
  · unfold colorOf
    cases hf : rs.find? (fun r' => r'.1 == r.2.1 || r'.2.1 == r.2.1) with
    | none =>
      have := List.find?_eq_none.1 hf r hr
      simp at this
    | some r' =>
      have hr' := List.mem_of_find?_eq_some hf
      have hq := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      by_cases he : r' = r
      · subst he
        simp [huv]
      · have hpo := (pairOk_iff r' r).1 (pairOk_of_mem hp hr' hr he)
        dsimp only
        split_ifs with h₁
        · exact hpo.2.2.2.1 h₁
        · exact hpo.2.2.2.2.2 (hq.resolve_left h₁)

private theorem nodup_of_allPairs {rs : List Rec} (hp : allPairs rs = true) : rs.Nodup :=
  ((allPairs_iff rs).1 hp).imp fun {r s} h hrs => by
    subst hrs
    exact ((pairOk_iff r r).1 h).1 ⟨rfl, rfl⟩

/-- For a list of records with distinct endpoints that passes `allPairs`, the two endpoints of a
link record of the list are its linked endpoint and the color that `colorOf` gives that
endpoint. -/
private theorem link_ends {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    (r.1 = linked r ∧ r.2.1 = colorOf rs (linked r)) ∨
      (r.2.1 = linked r ∧ r.1 = colorOf rs (linked r)) := by
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · exact Or.inl ⟨rfl, by rw [c₁, h]⟩
  · exact Or.inr ⟨rfl, by rw [c₂, hl.resolve_left h]⟩

/-- In a list of records with distinct endpoints that passes `allPairs`, two link records with the
same linked endpoint are equal. -/
private theorem linked_inj {rs : List Rec} (hs : ∀ r ∈ rs, r.1 ≠ r.2.1) (hp : allPairs rs = true)
    {r s : Rec} (hr : r ∈ rs) (hs' : s ∈ rs) (hlr : link r = true) (hls : link s = true)
    (he : linked r = linked s) : r = s := by
  by_contra hne
  have hpo := (pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)
  rcases link_ends hs hp hr hlr with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases link_ends hs hp hs' hls with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> rw [he] at a₁ a₂
  · exact hpo.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₁.trans b₁.symm, a₂.trans b₂.symm⟩
  · exact hpo.2.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩
  · exact hpo.1 ⟨a₂.trans b₂.symm, a₁.trans b₁.symm⟩

/-- In a list of records that all pass `single n` and that passes `allPairs`, the vertex that a
link record of the list names as the color of its linked endpoint has itself as color. -/
private theorem colorOf_partner {n : ℕ} {rs : List Rec} (hs : ∀ r ∈ rs, single n r = true)
    (hp : allPairs rs = true) {r : Rec} (hr : r ∈ rs) (hl : link r = true) :
    colorOf rs (colorOf rs (linked r)) = colorOf rs (linked r) := by
  have hs' : ∀ r ∈ rs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  obtain ⟨-, -, -, h₁, h₂⟩ := (single_iff n r).1 (hs r hr)
  obtain ⟨c₁, c₂⟩ := colorOf_rec hs' hp hr
  simp only [link, Bool.or_eq_true, beq_iff_eq] at hl
  unfold linked
  split_ifs with h
  · rw [c₁, h, c₂, h₁ h]
  · rw [c₂, hl.resolve_left h, c₁, h₂ (hl.resolve_left h)]

/-- For a finite set `F` of numbers below `n`, there are `n - |F|` vertices `v < n` outside `F`. -/
private theorem card_filter_not_mem {n : ℕ} {F : Finset ℕ} (hF : ∀ x ∈ F, x < n) :
    (Finset.univ.filter fun v : Fin n => v.val ∉ F).card = n - F.card := by
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => v.val ∈ F)
  have h₂ : (Finset.univ.filter fun v : Fin n => v.val ∈ F).card = F.card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      simpa using hv
    · intro a _ b _ h
      exact Fin.ext h
    · intro x hx
      exact ⟨⟨x, hF x hx⟩, by simpa using hx, rfl⟩
  simp only [Finset.card_univ, Fintype.card_fin] at h₁
  omega

/-! ### Soundness -/

/-- **Soundness of the DOMINATING SET certificate check.** Let $(n, E, K)$ be an instance of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, and let $C$ be a finite list of pairs of natural numbers that passes the
certificate check for $(n, E, K)$. Then $(n, E, K)$ is well formed and has a dominating set of at
most $K$ vertices.

Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$, $v < n$,
$u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$
give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$;
that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$
whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get equal colors;
and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem sound {n K : ℕ} {es cs : List (ℕ × ℕ)} (h : ok n K es cs = true) :
    WellFormed (n, es, K) ∧ DominatingSetFeasible (n, es, K) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hs⟩, hp⟩, hc⟩ := h
  have hmap := map_recs es cs hlen
  have hs₁ : ∀ r ∈ recs es cs, r.1 ≠ r.2.1 := fun r hr => ((single_iff n r).1 (hs r hr)).2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hmap]
    exact ((allPairs_iff _).1 hp).map _ fun r s hrs hEq => by
      have := (pairOk_iff r s).1 hrs
      simp only [Prod.mk.injEq] at hEq
      exact this.1 hEq
  · intro e he
    obtain ⟨r, hr, h₁, h₂⟩ := mem_es hlen he
    obtain ⟨hu, hv, huv, -, -⟩ := (single_iff n r).1 (hs r hr)
    refine ⟨h₁ ▸ hu, h₂ ▸ hv, fun h' => huv (h₁.trans (h'.trans h₂.symm)), fun hrev => ?_⟩
    obtain ⟨s, hs', g₁, g₂⟩ := mem_es hlen hrev
    have hne : r ≠ s := by
      rintro rfl
      exact huv (h₁.trans g₂.symm)
    exact ((pairOk_iff r s).1 (pairOk_of_mem hp hr hs' hne)).2.1
      ⟨h₁.trans g₂.symm, h₂.trans g₁.symm⟩
  · set rs := recs es cs with hrs
    let L := rs.filter fun r => link r
    let F : Finset ℕ := (L.map linked).toFinset
    have hL : ∀ r ∈ L, r ∈ rs ∧ link r = true := fun r hr => by
      simpa [L] using hr
    have hnd : (L.map linked).Nodup := by
      refine List.Nodup.map_on (fun r hr s hs' he => ?_) ((nodup_of_allPairs hp).filter _)
      exact linked_inj hs₁ hp (hL r hr).1 (hL s hs').1 (hL r hr).2 (hL s hs').2 he
    have hFc : F.card = rs.countP link := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, List.countP_eq_length_filter]
    have hmem : ∀ x, x ∈ F ↔ ∃ r ∈ rs, link r = true ∧ linked r = x := fun x => by
      simp only [F, L, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨r, ⟨h₁, h₂⟩, h₃⟩
        exact ⟨r, h₁, h₂, h₃⟩
      · rintro ⟨r, h₁, h₂, h₃⟩
        exact ⟨r, ⟨h₁, h₂⟩, h₃⟩
    have hlt : ∀ r ∈ rs, linked r < n := fun r hr => by
      obtain ⟨hu, hv, -⟩ := (single_iff n r).1 (hs r hr)
      unfold linked
      split_ifs
      · exact hu
      · exact hv
    have hFn : ∀ x ∈ F, x < n := fun x hx => by
      obtain ⟨r, hr, -, rfl⟩ := (hmem x).1 hx
      exact hlt r hr
    refine ⟨Finset.univ.filter fun v : Fin n => v.val ∉ F, ?_, fun v => ?_⟩
    · change (Finset.univ.filter fun v : Fin n => v.val ∉ F).card ≤ K
      rw [card_filter_not_mem hFn, hFc]
      omega
    · by_cases hv : v.val ∈ F
      · obtain ⟨r, hr, hl, hrv⟩ := (hmem _).1 hv
        obtain ⟨y, hy⟩ : ∃ y, colorOf rs (linked r) = y := ⟨_, rfl⟩
        have hyy : colorOf rs y = y := by
          rw [← hy]
          exact colorOf_partner hs hp hr hl
        have hends := link_ends hs₁ hp hr hl
        rw [hy, hrv] at hends
        obtain ⟨hu, hv', -⟩ := (single_iff n r).1 (hs r hr)
        have hyn : y < n := by
          rcases hends with ⟨-, h₂⟩ | ⟨-, h₂⟩
          · rw [← h₂]
            exact hv'
          · rw [← h₂]
            exact hu
        have hyF : y ∉ F := by
          intro hyF
          obtain ⟨s, hs', hls, hsy⟩ := (hmem y).1 hyF
          have hne := hs₁ s hs'
          have hse := link_ends hs₁ hp hs' hls
          rw [hsy, hyy] at hse
          rcases hse with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
          · exact hne (g₁.trans g₂.symm)
          · exact hne (g₂.trans g₁.symm)
        refine Or.inr ⟨⟨y, hyn⟩, by simpa using hyF, ?_⟩
        have hre : (r.1, r.2.1) ∈ es := by
          rw [← hmap]
          exact List.mem_map.2 ⟨r, hr, rfl⟩
        change (⟨y, hyn⟩ : Fin n) ≠ v ∧ ((y, v.val) ∈ es ∨ (v.val, y) ∈ es)
        refine ⟨fun h => hyF (by rw [show y = v.val from congrArg Fin.val h]; exact hv), ?_⟩
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · right
          rw [← h₁, ← h₂]
          exact hre
        · left
          rw [← h₁, ← h₂]
          exact hre
      · exact Or.inl (by simpa using hv)

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification
/-!
## DOMINATING SET: completeness of the certificate and the NP characterization
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs pairOk allPairs pairOk_iff allPairs_iff recs_map encoded_pairs_length witnessBound
    eval_witnessBound)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (enc_le_be)

/-- **Completeness of the DOMINATING SET certificate check.** Let $(n, E, K)$ be an instance of
DOMINATING SET, a triple of a natural number $n$, a finite list $E$ of pairs of natural numbers and
a natural number $K$, that is well formed and has a dominating set of at most $K$ vertices. Then
some finite list $C$ of pairs of natural numbers passes the certificate check for $(n, E, K)$, has
as many entries as $E$, and has both components of each of its pairs among the endpoints of the
edges of $E$.

Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$, $v < n$,
$u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$
give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$;
that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$
whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get equal colors;
and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem complete {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : DominatingSetFeasible (n, es, K)) :
    ∃ cs : List (ℕ × ℕ), ok n K es cs = true ∧ cs.length = es.length ∧
      ∀ c ∈ cs, c.1 ∈ es.map Prod.fst ++ es.map Prod.snd ∧
        c.2 ∈ es.map Prod.fst ++ es.map Prod.snd := by
  classical
  obtain ⟨S, hSK, hdom⟩ := hf
  obtain ⟨hnd, hwf⟩ := hw
  have hd : ∀ v : Fin n, v ∉ S → ∃ u ∈ S, (Graph (n, es, K)).Adj u v := fun v hv =>
    (hdom v).resolve_left hv
  let d : ∀ v : Fin n, v ∉ S → Fin n := fun v hv => Classical.choose (hd v hv)
  have hdS : ∀ v hv, d v hv ∈ S := fun v hv => (Classical.choose_spec (hd v hv)).1
  have hdA : ∀ v hv, d v hv ≠ v ∧ (((d v hv).val, v.val) ∈ es ∨ (v.val, (d v hv).val) ∈ es) :=
    fun v hv => (Classical.choose_spec (hd v hv)).2
  let col : ℕ → ℕ := fun x =>
    if h : x < n then (if hx : (⟨x, h⟩ : Fin n) ∈ S then x else (d ⟨x, h⟩ hx).val) else x
  have hcol_in : ∀ x (h : x < n), (⟨x, h⟩ : Fin n) ∈ S → col x = x := fun x h hx => by
    simp only [col, h, hx, ↓reduceDIte]
  have hcol_out : ∀ x (h : x < n) (hx : (⟨x, h⟩ : Fin n) ∉ S), col x = (d ⟨x, h⟩ hx).val :=
    fun x h hx => by simp only [col, h, hx, ↓reduceDIte]
  have hcol_link : ∀ x y, x < n → y < n → col x = y → x ≠ y → col y = y := by
    intro x y hx hy hxy hne
    by_cases hS : (⟨x, hx⟩ : Fin n) ∈ S
    · exact absurd ((hcol_in x hx hS).symm.trans hxy) hne
    · rw [hcol_out x hx hS] at hxy
      have : (⟨y, hy⟩ : Fin n) = d ⟨x, hx⟩ hS := Fin.ext hxy.symm
      exact hcol_in y hy (this ▸ hdS _ hS)
  have hends : ∀ x ∈ es.map Prod.fst ++ es.map Prod.snd,
      col x ∈ es.map Prod.fst ++ es.map Prod.snd := by
    intro x hx
    have hxn : x < n := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact (hwf e he).1
      · exact (hwf e he).2.1
    by_cases hS : (⟨x, hxn⟩ : Fin n) ∈ S
    · rw [hcol_in x hxn hS]
      exact hx
    · rw [hcol_out x hxn hS]
      simp only [List.mem_append, List.mem_map]
      rcases (hdA _ hS).2 with h | h
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨_, h, rfl⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun e => (col e.1, col e.2)
  refine ⟨es.map g, ?_, by simp, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, recs_map,
      List.length_map, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hu, hv, huv, -⟩ := hwf e he
      rw [single_iff]
      exact ⟨hu, hv, huv, fun h => hcol_link _ _ hu hv h huv,
        fun h => hcol_link _ _ hv hu h (Ne.symm huv)⟩
    · rw [allPairs_iff, List.pairwise_map]
      refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      rw [pairOk_iff]
      dsimp only
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, fun h => by simp only [g, h],
        fun h => by simp only [g, h], fun h => by simp only [g, h], fun h => by simp only [g, h]⟩
      have := (hwf e' he').2.2.2
      apply this
      have : (e'.2, e'.1) = e := Prod.ext h.1.symm h.2.symm
      rw [this]
      exact he
    · let p : ℕ × ℕ → Bool := fun e => col e.1 == e.2 || col e.2 == e.1
      have hcount : (es.map fun e => (e.1, e.2, (g e).1, (g e).2)).countP link =
          es.countP p := by
        rw [List.countP_map]
        rfl
      rw [hcount]
      let φ : Fin n → ℕ × ℕ := fun v =>
        if hv : v ∈ S then (v.val, v.val) else
          if (v.val, (d v hv).val) ∈ es then (v.val, (d v hv).val) else ((d v hv).val, v.val)
      have hφ : ∀ v ∈ Sᶜ, φ v ∈ (es.filter p).toFinset := by
        intro v hv
        rw [Finset.mem_compl] at hv
        rw [List.mem_toFinset, List.mem_filter]
        have hcv : col v.val = (d v hv).val := hcol_out v.val v.isLt hv
        simp only [φ, hv, ↓reduceDIte]
        split_ifs with h
        · exact ⟨h, by simp [p, hcv]⟩
        · exact ⟨(hdA v hv).2.resolve_right h, by simp [p, hcv]⟩
      have hinj : Set.InjOn φ (Sᶜ : Finset (Fin n)) := by
        intro v hv v' hv' he
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hv hv'
        simp only [φ, hv, hv', ↓reduceDIte] at he
        split_ifs at he with h₁ h₂ h₂
        · exact Fin.ext (Prod.ext_iff.1 he).1
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1 : v = d v' hv') ▸ hdS v' hv') hv
        · exact absurd ((Fin.ext (Prod.ext_iff.1 he).1.symm : v' = d v hv) ▸ hdS v hv) hv'
        · exact Fin.ext (Prod.ext_iff.1 he).2
      have h₁ := Finset.card_le_card_of_injOn φ hφ hinj
      have h₂ := List.toFinset_card_le (es.filter p)
      have h₃ := Finset.card_compl S
      rw [List.countP_eq_length_filter]
      simp only [Fintype.card_fin] at h₃
      have h₄ := Finset.card_le_univ S
      simp only [Fintype.card_fin] at h₄
      have hSK' : S.card ≤ K := hSK
      change n ≤ K + _
      omega
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    exact ⟨hends _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      hends _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩

-- GRAPH COLORING's `witness_length_le` bounds the colors themselves; here the colors are vertices,
-- whose values need not be polynomial in the input length, so the bound is on their bit sizes.
private theorem witness_length_le (cs : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ c ∈ cs, c.1.size ≤ M ∧ c.2.size ≤ M) :
    (bitEncode cs).length ≤ cs.length * (6 * M + 3) := by
  rw [encoded_pairs_length]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h₁ := (h c (by simp)).1
    have h₂ := (h c (by simp)).2
    have := ih fun d hd => h d (by simp [hd])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- The endpoints of the edges of the instance decoded from `x` have sizes at most `2 |x|`. -/
private theorem endpoint_size_le {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode (α := DominatingSetInstance) x = some (n, es, K)) :
    ∀ y ∈ es.map Prod.fst ++ es.map Prod.snd, y.size ≤ 2 * x.length := by
  obtain ⟨p, r, hx, -, hr⟩ := decoded_pair_parts hd
  obtain ⟨p₂, r₂, hr', hp₂, -⟩ := decoded_pair_parts hr
  have hproj := ListNatPair.projection_length_le hp₂
  have hlx : x.length = 2 * p.length + 1 + (2 * p₂.length + 1 + r₂.length) := by
    rw [hx, hr', List.length_append, List.length_append, length_delimit, length_delimit]
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · have := MetaMathlibExt.BinaryNatEncoding.length_encodeNat y ▸ enc_le_be hy
    omega
  · have := MetaMathlibExt.BinaryNatEncoding.length_encodeNat y ▸ enc_le_be hy
    omega

/-- **Certificate characterization of DOMINATING SET.** For every bit string $x$, of length $|x|$,
the decision problem DOMINATING SET accepts $x$ exactly when some bit string $w$ of length at most
$15(|x| + 1)^2$ makes the certificate verifier accept $(x, w)$.

The decision problem accepts $x$ exactly when the canonical bitstring decoder reads from $x$ an
instance $(n, E, K)$, a triple of a natural number $n$, a finite list $E$ of pairs of natural
numbers and a natural number $K$, that is well formed and has a dominating set of at most $K$
vertices. Well formed means that $E$ has no repeated entries and every $(u, v) \in E$ has $u < n$,
$v < n$, $u \ne v$ and $(v, u) \notin E$. A dominating set is a set $S$ of vertices of the graph on
$\{0, \dots, n - 1\}$ in which distinct $i$ and $j$ are adjacent when $(i, j)$ or $(j, i)$ belongs
to $E$, such that every vertex is in $S$ or adjacent to a vertex of $S$.

The verifier accepts $(x, w)$ exactly when the decoder reads an instance $(n, E, K)$ from $x$ and a
finite list $C$ of pairs of natural numbers from $w$, and $C$ passes the certificate check for
$(n, E, K)$. The certificate check for $(n, E, K)$ asks of a finite list $C$ of pairs of natural
numbers that $C$ give each edge $(u, v)$ of $E$, in order, one pair $(a, b)$, read as the colors of
$u$ and of $v$; that every edge have $u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$
and $a = u$ whenever $b = u$; that no two edges be equal or reversed, and that equal endpoints get
equal colors; and that $n \le K + T$, where $T$ is the number of edges with $a = v$ or $b = u$.

Source: derived here. -/
theorem dominatingSetDec_iff (x : List Bool) : dominatingSetDec x = true ↔
    ∃ w : List Bool, w.length ≤ witnessBound.eval x.length ∧ dsCheck x w = true := by
  rw [eval_witnessBound]
  constructor
  · intro hx
    unfold dominatingSetDec at hx
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hx; simp at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      rw [hd] at hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hw, hf⟩ := hx
      obtain ⟨cs, hok, hlen, hb⟩ := complete hw hf
      have hm : es.length ≤ x.length := decoded_middle_list_length_le hd
      have hs := endpoint_size_le hd
      refine ⟨bitEncode cs, ?_, ?_⟩
      · have := witness_length_le cs (2 * x.length) fun c hc =>
          ⟨hs _ (hb c hc).1, hs _ (hb c hc).2⟩
        rw [hlen] at this
        nlinarith
      · rw [dsCheck, hd, bitDecode_bitEncode]
        exact hok
  · rintro ⟨w, -, hc⟩
    unfold dsCheck at hc
    cases hd : bitDecode (α := DominatingSetInstance) x with
    | none => rw [hd] at hc; simp at hc
    | some i =>
      obtain ⟨n, es, K⟩ := i
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => rw [hd, hw] at hc; simp at hc
      | some cs =>
        rw [hd, hw] at hc
        unfold dominatingSetDec
        rw [hd]
        simp only [decide_eq_true_eq]
        exact sound hc

private theorem dominatingSetDec_mem_NP_of_isPolyTime
    (h : MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      dsCheck q.1 q.2) :
    dominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP :=
  ⟨witnessBound, fun q => dsCheck q.1 q.2, h, fun x => dominatingSetDec_iff x⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

/-!
## A bit-stack increment

`incr`: one carry step of the least-significant-bit-first increment `incrBits` of a raw stack,
moving the bits read onto a scratch stack; `incr_full` adds the move back.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification (Stk moveAll moveAll_run)

-- The carry-one case `incB true` of the public `Cslib.Complexity.Karp.SSVerify.incB`, whose module
-- this file does not import.
/-- Least-significant-bit-first increment of a raw bit list. -/
private def incrBits : List Bool → List Bool
  | [] => [true]
  | true :: r => false :: incrBits r
  | false :: r => true :: r

-- The carry-one case of the public `Cslib.Complexity.Karp.SSVerify.incB_encodeNat`.
private theorem incrBits_encodeNat (k : ℕ) :
    incrBits (Computability.encodeNat k) = Computability.encodeNat (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · subst hk
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hk, TM2Recursive.encodeNat_eq_cons (by omega : k + 1 ≠ 0)]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h₁ : decide (k % 2 = 1) = false := by simp [h]
        have h₂ : decide ((k + 1) % 2 = 1) = true := by simp; omega
        rw [h₁, h₂]
        simp only [incrBits]
        congr 2
        omega
      · have h₁ : decide (k % 2 = 1) = true := by simp [h]
        have h₂ : decide ((k + 1) % 2 = 1) = false := by simp; omega
        rw [h₁, h₂]
        simp only [incrBits]
        rw [ih (k / 2) (by omega)]
        congr 2
        omega

variable {K Λ : Type} [DecidableEq K] {M : Λ → TM2.Stmt (fun _ : K => Bool) Λ Bool}

/-- One carry step of the increment of the raw stack `c`, moving the bit read onto `t`: a `true`
becomes `false` and the carry goes on, a `false` or the end becomes `true` and it stops. -/
private def incr (c t : K) (self back : Λ) : TM2.Stmt (fun _ : K => Bool) Λ Bool :=
  .peek c (fun _ o => o.isNone) <| .branch id
    (.push t (fun _ => true) <| .goto fun _ => back)
    (.pop c (fun _ o => o.getD false) <| .branch id
      (.push t (fun _ => false) <| .goto fun _ => self)
      (.push t (fun _ => true) <| .goto fun _ => back))

private theorem incr_run {self back : Λ} {c t : K} (hp : M self = incr c t self back)
    (hct : c ≠ t) :
    ∀ (p : List Bool) (v : Bool) (S : Stk K), S c = p →
      ∃ v' S', RunLe M (p.length + 1) ⟨some self, v, S⟩ ⟨some back, v', S'⟩ ∧
        (S' t).reverse ++ S' c = (S t).reverse ++ incrBits p ∧
        (∀ k, k ≠ c → k ≠ t → S' k = S k) ∧ (S' t).length ≤ (S t).length + p.length + 1 := by
  intro p
  induction p with
  | nil =>
    intro v S hS
    have hS' : TM2.stepAux (M self) v S = ⟨some back, true, update S t (true :: S t)⟩ := by
      simp [hp, incr, TM2.stepAux, hS]
    refine ⟨true, _, ⟨1, le_rfl, Run.single hS'⟩, ?_, ?_, ?_⟩
    · simp [update_of_ne hct, hS, incrBits]
    · intro k _ hk
      simp [update_of_ne hk]
    · simp
  | cons b r ih =>
    intro v S hS
    cases b with
    | false =>
      have hS' : TM2.stepAux (M self) v S =
          ⟨some back, false, update (update S c r) t (true :: S t)⟩ := by
        simp [hp, incr, TM2.stepAux, hS, update_of_ne hct.symm]
      refine ⟨false, _, ⟨1, by simp, Run.single hS'⟩, ?_, ?_, ?_⟩
      · simp [update_of_ne hct, incrBits]
      · intro k hk₁ hk₂
        simp [update_of_ne hk₁, update_of_ne hk₂]
      · simp
    | true =>
      let S₁ := update (update S c r) t (false :: S t)
      obtain ⟨v', S', hr, h₁, h₂, h₃⟩ := ih true S₁ (by simp [S₁, update_of_ne hct])
      have hS' : TM2.stepAux (M self) v S = ⟨some self, true, S₁⟩ := by
        simp [hp, incr, TM2.stepAux, hS, S₁, update_of_ne hct.symm]
      have hstep : TM2.step M ⟨some self, v, S⟩ = some ⟨some self, true, S₁⟩ := by
        simp [TM2.step, hS']
      refine ⟨v', S', (RunLe.trans ⟨1, le_rfl, Run.head hstep (Run.zero _)⟩ hr).mono
        (by simp only [List.length_cons]; omega), ?_, ?_, ?_⟩
      · rw [h₁]
        simp [S₁, incrBits]
      · intro k hk₁ hk₂
        rw [h₂ k hk₁ hk₂]
        simp [S₁, update_of_ne hk₁, update_of_ne hk₂]
      · simp only [S₁, update_self, List.length_cons] at h₃
        simp only [List.length_cons]
        omega

/-- When `M self` is the carry step `incr c t self back`, `M back` moves the stack `t` back onto `c`
and goes to `next`, and `c ≠ t`, a run from `self` with `p` on `c` and `t` empty reaches `next`
within `2 |p| + 4` steps, with `incrBits p` on `c` and every other stack unchanged. -/
private theorem incr_full {self back next : Λ} {c t : K} (hp : M self = incr c t self back)
    (hb : M back = moveAll t c back next) (hct : c ≠ t) {p : List Bool} {S : Stk K}
    (hc : S c = p) (ht : S t = []) (v : Bool) :
    ∃ v', RunLe M (2 * p.length + 4) ⟨some self, v, S⟩
      ⟨some next, v', update S c (incrBits p)⟩ := by
  obtain ⟨v₁, S₁, r₁, h₁, h₂, h₃⟩ := incr_run hp hct p v S hc
  obtain ⟨v₂, r₂⟩ := moveAll_run hb hct.symm v₁ S₁
  have he : update (update S₁ t []) c ((S₁ t).reverse ++ S₁ c) = update S c (incrBits p) := by
    funext k
    by_cases hk₁ : k = c
    · subst hk₁
      simp [h₁, ht]
    · by_cases hk₂ : k = t
      · subst hk₂
        simp [update_of_ne hk₁, ht]
      · simp [update_of_ne hk₁, update_of_ne hk₂, h₂ k hk₁ hk₂]
  rw [he] at r₂
  rw [ht] at h₃
  exact ⟨v₂, (r₁.trans (r₂.le le_rfl)).mono (by simp at h₃; omega)⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

/-!
## The check phase of the DOMINATING SET verifier

A component on the stacks `GraphColoring.Verification.Check.K` of the GRAPH COLORING check phase.
It starts with the canonical encodings `N` of `n` and `Kc` of `K`, and the canonical list
encodings `U`, `V`, `A`, `B` of the first endpoints, second endpoints, first colors and second
colors. It repeatedly takes the top record off `U, V, A, B` into the holding stacks
`HU, HV, HA, HB`, tests it alone (`single`), adds one to `Kc` in binary when it is a link record
(`incr`), and tests it against every later record (`pairOk`), moving the later records onto the
temporary stacks `TU, TV, TA, TB` and back. When the records run out, it accepts exactly when
`Kc` is not below `N`. The comparisons use the scratch stacks `S1`, `S2`, and the increment uses
`S1`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Stk moveAll mvBlk eqHB eqRaw ltRaw)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check
  (K F src hold tmp TL Kind)

/-- The test sites. -/
private inductive Site | lu | lv | nuv | av | bv | bu | au
  | e1 | e2 | aa | e2' | bb | e3 | e4 | ab | e4' | ba | fin
  deriving DecidableEq

private instance : Fintype Site where
  elems := ⟨↑[Site.lu, .lv, .nuv, .av, .bv, .bu, .au, .e1, .e2, .aa, .e2', .bb, .e3, .e4, .ab,
    .e4', .ba, .fin], by decide⟩
  complete k := by cases k <;> decide

/-- The labels. -/
private inductive Lab | oh | oh2 | oh3 | cp (i : F) | cq (i : F) | t (s : Site) (l : TL) | ic | ib
  | ih | ih2 | mv (i : F) | rs (i : F) | cl (i : F) | yes | no
  deriving DecidableEq

/-- Every label is named by a small sum type. -/
private def labOf : (Fin 9 ⊕ F ⊕ F ⊕ (Site × TL) ⊕ F ⊕ F ⊕ F) → Lab
  | .inl i => match i with
    | 0 => .oh | 1 => .oh2 | 2 => .oh3 | 3 => .ic | 4 => .ib | 5 => .ih | 6 => .ih2
    | 7 => .yes | _ => .no
  | .inr (.inl i) => .cp i
  | .inr (.inr (.inl i)) => .cq i
  | .inr (.inr (.inr (.inl p))) => .t p.1 p.2
  | .inr (.inr (.inr (.inr (.inl i)))) => .mv i
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .rs i
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) => .cl i

private instance : Fintype Lab :=
  Fintype.ofSurjective labOf fun l => by
    cases l with
    | oh => exact ⟨.inl 0, rfl⟩
    | oh2 => exact ⟨.inl 1, rfl⟩
    | oh3 => exact ⟨.inl 2, rfl⟩
    | ic => exact ⟨.inl 3, rfl⟩
    | ib => exact ⟨.inl 4, rfl⟩
    | ih => exact ⟨.inl 5, rfl⟩
    | ih2 => exact ⟨.inl 6, rfl⟩
    | yes => exact ⟨.inl 7, rfl⟩
    | no => exact ⟨.inl 8, rfl⟩
    | cp i => exact ⟨.inr (.inl i), rfl⟩
    | cq i => exact ⟨.inr (.inr (.inl i)), rfl⟩
    | t s l => exact ⟨.inr (.inr (.inr (.inl (s, l)))), rfl⟩
    | mv i => exact ⟨.inr (.inr (.inr (.inr (.inl i)))), rfl⟩
    | rs i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl i))))), rfl⟩
    | cl i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr i))))), rfl⟩

/-- The kind of a site. -/
private def Site.kind : Site → Kind
  | .lu | .lv | .fin => .lt
  | .nuv | .av | .bv | .bu | .au => .raw
  | _ => .hb

/-- The first compared stack of a site. -/
private def Site.h : Site → K
  | .lu | .nuv | .e1 | .e3 => .HU
  | .lv | .e2 | .e2' | .e4 | .e4' => .HV
  | .av | .au | .aa | .ab => .HA
  | .bv | .bu | .bb | .ba => .HB
  | .fin => .Kc

/-- The second compared stack of a site. -/
private def Site.x : Site → K
  | .lu | .lv | .fin => .N
  | .nuv | .av | .bv => .HV
  | .bu | .au => .HU
  | .e1 | .e4 | .e4' => .U
  | .e2 | .e2' | .e3 => .V
  | .aa | .ba => .A
  | .bb | .ab => .B

/-- Where a test continues with outcome `o`. -/
private def Site.out : Site → Bool → Lab
  | .lu, o => if o then .t .lv (.loop false) else .no
  | .lv, o => if o then .t .nuv (.loop false) else .no
  | .nuv, o => if o then .no else .t .av (.loop false)
  | .av, o => if o then .t .bv (.loop false) else .t .bu (.loop false)
  | .bv, o => if o then .ic else .no
  | .bu, o => if o then .t .au (.loop false) else .ih
  | .au, o => if o then .ic else .no
  | .e1, o => if o then .t .e2 (.loop false) else .t .e2' (.loop false)
  | .e2, o => if o then .no else .t .aa (.loop false)
  | .aa, o => if o then .t .e2' (.loop false) else .no
  | .e2', o => if o then .t .bb (.loop false) else .t .e3 (.loop false)
  | .bb, o => if o then .t .e3 (.loop false) else .no
  | .e3, o => if o then .t .e4 (.loop false) else .t .e4' (.loop false)
  | .e4, o => if o then .no else .t .ab (.loop false)
  | .ab, o => if o then .t .e4' (.loop false) else .no
  | .e4', o => if o then .t .ba (.loop false) else .mv .u
  | .ba, o => if o then .mv .u else .no
  | .fin, o => if o then .no else .yes

/-- Peek at a stack: go to `ne` if it has a symbol, to `em` if it is empty. -/
private def peekS (k : K) (ne em : Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  .peek k (fun _ o => o.isSome) <| .branch id (.goto fun _ => ne) (.goto fun _ => em)

/-- The program. -/
private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .oh => peekS .U .oh3 .oh2
  | .oh2 => peekS .A .no (.t .fin (.loop false))
  | .oh3 => peekS .A (.cp .u) .no
  | .cp i => Cslib.Complexity.FramedCNF.Block.read (src i) .S1 (fun x => some x) id (.cp i)
      (.cq i) .no
  | .cq i => moveAll .S1 (hold i) (.cq i) (match i.next with
      | some j => .cp j
      | none => .t .lu (.loop false))
  | .t s (.loop f) => match s.kind with
      | .lt => ltRaw s.h s.x .S1 .S2 (fun f => .t s (.loop f)) (fun o => .t s (.r1 o)) f
      | .raw => eqRaw s.h s.x .S1 .S2 (.t s (.loop false)) (.t s (.r1 true)) (.t s (.r1 false))
      | .hb => eqHB s.h s.x .S1 .S2 (.t s (.loop false)) (.t s (.r1 true)) (.t s (.r1 false))
  | .t s (.r1 o) => moveAll .S1 s.h (.t s (.r1 o)) (.t s (.r2 o))
  | .t s (.r2 o) => moveAll .S2 s.x (.t s (.r2 o)) (s.out o)
  | .ic => incr .Kc .S1 .ic .ib
  | .ib => moveAll .S1 .Kc .ib .ih
  | .ih => peekS .U .ih2 (.rs .u)
  | .ih2 => peekS .A (.t .e1 (.loop false)) (.rs .u)
  | .mv i => mvBlk (src i) (tmp i) (.mv i) (match i.next with
      | some j => .mv j
      | none => .ih)
  | .rs i => moveAll (tmp i) (src i) (.rs i) (match i.next with
      | some j => .rs j
      | none => .cl .u)
  | .cl i => moveAll (hold i) .Z (.cl i) (match i.next with
      | some j => .cl j
      | none => .oh)
  | .yes | .no => .halt

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

/-!
## The check phase as list recursion

`checkP` is what the check-phase machine computes from the endpoint lists `us`, `vs` and the
color lists `as`, `bs`; `checkP_eq_ok` identifies it with `ok`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Rec recs allPairs innerP innerP_eq)

/-- Every record alone and against every later record, adding the link records to the count `c`,
and at the end `n ≤ c`. It stops when the endpoints or the colors run out. -/
private def outerP (n : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | c, [], _, [], _ => decide (n ≤ c)
  | c, u :: us, v :: vs, a :: as, b :: bs =>
      single n (u, v, a, b) && innerP (u, v, a, b) us vs as bs &&
        outerP n (if link (u, v, a, b) then c + 1 else c) us vs as bs
  | _, _, _, _, _ => false

/-- The check phase. -/
private def checkP (n K : ℕ) (us vs as bs : List ℕ) : Bool := outerP n K us vs as bs

private theorem outerP_eq (n : ℕ) : ∀ (c : ℕ) (es cs : List (ℕ × ℕ)),
    outerP n c (es.map Prod.fst) (es.map Prod.snd) (cs.map Prod.fst) (cs.map Prod.snd) =
      (es.length == cs.length && (recs es cs).all (single n) && allPairs (recs es cs) &&
        decide (n ≤ c + (recs es cs).countP link))
  | c, [], [] => by simp [outerP, recs, allPairs]
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | c, e :: es, d :: cs => by
    simp only [List.map_cons, outerP, recs, List.zipWith_cons_cons, List.all_cons,
      allPairs, List.length_cons, List.countP_cons]
    rw [innerP_eq, outerP_eq n _ es cs]
    simp only [recs]
    have hc : (if link (e.1, e.2, d.1, d.2) = true then c + 1 else c) +
        (List.zipWith (fun e c => (e.1, e.2, c.1, c.2)) es cs).countP link =
        c + ((List.zipWith (fun e c => (e.1, e.2, c.1, c.2)) es cs).countP link +
          if link (e.1, e.2, d.1, d.2) = true then 1 else 0) := by
      split_ifs <;> omega
    simp only [hc]
    cases single n (e.1, e.2, d.1, d.2) <;>
      cases (List.zipWith (fun e c => (e.1, e.2, c.1, c.2)) es cs).all
        (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.pairOk
          (e.1, e.2, d.1, d.2)) <;> simp [Bool.and_comm, Bool.and_left_comm]

private theorem checkP_eq_ok (n K : ℕ) (es cs : List (ℕ × ℕ)) :
    checkP n K (es.map Prod.fst) (es.map Prod.snd) (cs.map Prod.fst) (cs.map Prod.snd) =
      ok n K es cs := by
  rw [checkP, outerP_eq, ok]

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

/-!
## Runs of the check phase: single steps and test chains

`Reaches l B S T`: from label `l` the program reaches `T` within `B` steps, leaving the stacks `S`
unchanged. The pair tests reach `mv u` exactly when `pairOk` holds (`pair_reaches`), and the
single tests reach `ic` for a passing link record, `ih` for another passing record and `no`
otherwise (`single_reaches`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Stk ltSer ltRaw_test eqRaw_test eqHB_test ltSer_false_encodeNat pairOk)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (K F src hold tmp TL Kind
  Regs)

local notation "e" => Computability.encodeNat

/-! ### Peeks -/

private theorem peek_run {l ne em : Lab} {k : K} (hp : prog l = peekS k ne em) (v : Bool)
    (S : Stk K) :
    Run prog 1 ⟨some l, v, S⟩ ⟨some (if S k ≠ [] then ne else em), (S k).head?.isSome, S⟩ := by
  apply Run.single
  cases h : S k <;> simp [hp, peekS, TM2.stepAux, h]

private theorem peek_ne {l ne em : Lab} {k : K} (hp : prog l = peekS k ne em) (v : Bool) {S : Stk K}
    (h : S k ≠ []) : ∃ v', RunLe prog 1 ⟨some l, v, S⟩ ⟨some ne, v', S⟩ :=
  ⟨_, by
    have r := (peek_run hp v S).le le_rfl
    have he : (if S k ≠ [] then ne else em) = ne := by simp [h]
    rwa [he] at r⟩

private theorem peek_em {l ne em : Lab} {k : K} (hp : prog l = peekS k ne em) (v : Bool) {S : Stk K}
    (h : S k = []) : ∃ v', RunLe prog 1 ⟨some l, v, S⟩ ⟨some em, v', S⟩ :=
  ⟨_, by
    have r := (peek_run hp v S).le le_rfl
    have he : (if S k ≠ [] then ne else em) = em := by simp [h]
    rwa [he] at r⟩

/-! ### Tests -/

private theorem site_distinct (s : Site) : Distinct4 s.h s.x .S1 .S2 := by
  cases s <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem test_lt {s : Site} (hk : s.kind = .lt) {p q : List Bool} {S : Stk K}
    (hh : S s.h = p) (hx : S s.x = q) (h₁ : S .S1 = []) (h₂ : S .S2 = []) (v : Bool) :
    ∃ v', RunLe prog (3 * p.length + 5) ⟨some (.t s (.loop false)), v, S⟩
      ⟨some (s.out (ltSer false p q)), v', S⟩ :=
  ltRaw_test (M := prog) (self := fun f => .t s (.loop f)) (r₁ := fun o => .t s (.r1 o))
    (r₂ := fun o => .t s (.r2 o)) (out := s.out) (fun f => by simp [prog, hk]) (fun _ => rfl)
    (fun _ => rfl) (site_distinct s) hh hx h₁ h₂ v

private theorem test_raw {s : Site} (hk : s.kind = .raw) {p q : List Bool} {S : Stk K}
    (hh : S s.h = p) (hx : S s.x = q) (h₁ : S .S1 = []) (h₂ : S .S2 = []) (v : Bool) :
    ∃ v', RunLe prog (3 * p.length + 5) ⟨some (.t s (.loop false)), v, S⟩
      ⟨some (s.out (decide (p = q))), v', S⟩ :=
  eqRaw_test (M := prog) (self := .t s (.loop false)) (r₁ := fun o => .t s (.r1 o))
    (r₂ := fun o => .t s (.r2 o)) (out := s.out) (by simp [prog, hk]) (fun _ => rfl)
    (fun _ => rfl) (site_distinct s) hh hx h₁ h₂ v

private theorem test_hb {s : Site} (hk : s.kind = .hb) {p q rest : List Bool} {S : Stk K}
    (hh : S s.h = p) (hx : S s.x = delimit q ++ rest) (h₁ : S .S1 = []) (h₂ : S .S2 = [])
    (v : Bool) :
    ∃ v', RunLe prog (4 * q.length + 5) ⟨some (.t s (.loop false)), v, S⟩
      ⟨some (s.out (decide (p = q))), v', S⟩ :=
  eqHB_test (M := prog) (self := .t s (.loop false)) (r₁ := fun o => .t s (.r1 o))
    (r₂ := fun o => .t s (.r2 o)) (out := s.out) (by simp [prog, hk]) (fun _ => rfl)
    (fun _ => rfl) (site_distinct s) hx hh h₁ h₂ v

/-- Canonical encodings are equal exactly when the numbers are. -/
private theorem decide_e_eq (x z : ℕ) : decide (e x = e z) = decide (x = z) :=
  decide_eq_decide.2 ⟨fun h => by simpa using congrArg Computability.decodeNat h, fun h => h ▸ rfl⟩

/-! ### Test chains -/

/-- From `l` the program reaches `T` within `B` steps, with the stacks unchanged. -/
private def Reaches (l : Lab) (B : ℕ) (S : Stk K) (T : Lab) : Prop :=
  ∀ v, ∃ v', RunLe prog B ⟨some l, v, S⟩ ⟨some T, v', S⟩

private theorem Reaches.mono {l : Lab} {B B' : ℕ} {S : Stk K} {T : Lab} (h : Reaches l B S T)
    (hB : B ≤ B') : Reaches l B' S T := fun v => by
  obtain ⟨v', r⟩ := h v
  exact ⟨v', r.mono hB⟩

private theorem Reaches.congr {l : Lab} {B : ℕ} {S : Stk K} {T T' : Lab} (h : Reaches l B S T)
    (hT : T = T') : Reaches l B S T' := hT ▸ h

private theorem reaches_self {S : Stk K} (l : Lab) : Reaches l 0 S l :=
  fun v => ⟨v, RunLe.refl _ _⟩

/-- A test with outcome `o` followed by the continuations for both outcomes. -/
private theorem Reaches.step {l : Lab} {B C : ℕ} {S : Stk K} {o : Bool} {T₁ T₀ : Lab}
    {out : Bool → Lab} (ht : ∀ v, ∃ v', RunLe prog C ⟨some l, v, S⟩ ⟨some (out o), v', S⟩)
    (h₁ : Reaches (out true) B S T₁) (h₀ : Reaches (out false) B S T₀) :
    Reaches l (B + C) S (cond o T₁ T₀) := by
  intro v
  obtain ⟨v₁, r₁⟩ := ht v
  cases o
  · obtain ⟨v₂, r₂⟩ := h₀ v₁
    exact ⟨v₂, (r₁.trans r₂).mono (by omega)⟩
  · obtain ⟨v₂, r₂⟩ := h₁ v₁
    exact ⟨v₂, (r₁.trans r₂).mono (by omega)⟩

private theorem hb_step {s : Site} (hk : s.kind = .hb) {x z : ℕ} {rest : List Bool} {S : Stk K}
    (hh : S s.h = e x) (hx : S s.x = delimit (e z) ++ rest) (h₁ : S .S1 = []) (h₂ : S .S2 = [])
    {Q B : ℕ} (hQ : (e z).length ≤ Q) {T₁ T₀ : Lab}
    (ht : Reaches (s.out true) B S T₁) (hf : Reaches (s.out false) B S T₀) :
    Reaches (.t s (.loop false)) (B + (4 * Q + 5)) S (cond (decide (x = z)) T₁ T₀) := by
  refine Reaches.step (fun v => ?_) ht hf
  obtain ⟨v₁, r₁⟩ := test_hb hk hh hx h₁ h₂ v
  rw [decide_e_eq] at r₁
  exact ⟨v₁, r₁.mono (by omega)⟩

private theorem lt_step {s : Site} (hk : s.kind = .lt) {x z : ℕ} {S : Stk K}
    (hh : S s.h = e x) (hx : S s.x = e z) (h₁ : S .S1 = []) (h₂ : S .S2 = [])
    {Q B : ℕ} (hQ : (e x).length ≤ Q) {T₁ T₀ : Lab}
    (ht : Reaches (s.out true) B S T₁) (hf : Reaches (s.out false) B S T₀) :
    Reaches (.t s (.loop false)) (B + (4 * Q + 5)) S (cond (decide (x < z)) T₁ T₀) := by
  refine Reaches.step (fun v => ?_) ht hf
  obtain ⟨v₁, r₁⟩ := test_lt hk hh hx h₁ h₂ v
  rw [ltSer_false_encodeNat] at r₁
  exact ⟨v₁, r₁.mono (by omega)⟩

private theorem raw_step {s : Site} (hk : s.kind = .raw) {x z : ℕ} {S : Stk K}
    (hh : S s.h = e x) (hx : S s.x = e z) (h₁ : S .S1 = []) (h₂ : S .S2 = [])
    {Q B : ℕ} (hQ : (e x).length ≤ Q) {T₁ T₀ : Lab}
    (ht : Reaches (s.out true) B S T₁) (hf : Reaches (s.out false) B S T₀) :
    Reaches (.t s (.loop false)) (B + (4 * Q + 5)) S (cond (decide (x = z)) T₁ T₀) := by
  refine Reaches.step (fun v => ?_) ht hf
  obtain ⟨v₁, r₁⟩ := test_raw hk hh hx h₁ h₂ v
  rw [decide_e_eq] at r₁
  exact ⟨v₁, r₁.mono (by omega)⟩

section Chains

variable {r : Regs} {x₁ x₂ x₃ x₄ u v a b Q : ℕ} {RU RV RA RB : List Bool}
  (hHU : r.HU = e x₁) (hHV : r.HV = e x₂) (hHA : r.HA = e x₃) (hHB : r.HB = e x₄)

include hHU hHV hHA hHB in
private theorem pair_reaches (hU : r.U = delimit (e u) ++ RU) (hV : r.V = delimit (e v) ++ RV)
    (hA : r.A = delimit (e a) ++ RA) (hB : r.B = delimit (e b) ++ RB)
    (qu : (e u).length ≤ Q) (qv : (e v).length ≤ Q) (qa : (e a).length ≤ Q)
    (qb : (e b).length ≤ Q) :
    Reaches (.t .e1 (.loop false)) (10 * (4 * Q + 5)) r.stk
      (cond (pairOk (x₁, x₂, x₃, x₄) (u, v, a, b)) (.mv .u) .no) := by
  have z₁ : r.stk .S1 = [] := rfl
  have z₂ : r.stk .S2 = [] := rfl
  have yes0 : Reaches (.mv .u) 0 r.stk (.mv .u) := reaches_self _
  have no0 : Reaches .no 0 r.stk .no := reaches_self _
  have Rba := hb_step (s := .ba) (B := 0) rfl hHB hA z₁ z₂ qa yes0 no0
  have Re4' := hb_step (s := .e4') (B := 1 * (4 * Q + 5)) rfl hHV hU z₁ z₂ qu
    (Rba.mono (by omega)) (yes0.mono (by omega))
  have Rab := hb_step (s := .ab) (B := 2 * (4 * Q + 5)) rfl hHA hB z₁ z₂ qb
    (Re4'.mono (by omega)) (no0.mono (by omega))
  have Re4 := hb_step (s := .e4) (B := 3 * (4 * Q + 5)) rfl hHV hU z₁ z₂ qu
    (no0.mono (by omega)) (Rab.mono (by omega))
  have Re3 := hb_step (s := .e3) (B := 4 * (4 * Q + 5)) rfl hHU hV z₁ z₂ qv
    (Re4.mono (by omega)) (Re4'.mono (by omega))
  have Rbb := hb_step (s := .bb) (B := 5 * (4 * Q + 5)) rfl hHB hB z₁ z₂ qb
    (Re3.mono (by omega)) (no0.mono (by omega))
  have Re2' := hb_step (s := .e2') (B := 6 * (4 * Q + 5)) rfl hHV hV z₁ z₂ qv
    (Rbb.mono (by omega)) (Re3.mono (by omega))
  have Raa := hb_step (s := .aa) (B := 7 * (4 * Q + 5)) rfl hHA hA z₁ z₂ qa
    (Re2'.mono (by omega)) (no0.mono (by omega))
  have Re2 := hb_step (s := .e2) (B := 8 * (4 * Q + 5)) rfl hHV hV z₁ z₂ qv
    (no0.mono (by omega)) (Raa.mono (by omega))
  have Re1 := hb_step (s := .e1) (B := 9 * (4 * Q + 5)) rfl hHU hU z₁ z₂ qu
    (Re2.mono (by omega)) (Re2'.mono (by omega))
  refine (Re1.mono (by omega)).congr ?_
  simp only [pairOk, beq_eq_decide, bne, Bool.cond_eq_ite]
  generalize decide (x₁ = u) = d₁; generalize decide (x₂ = v) = d₂
  generalize decide (x₁ = v) = d₃; generalize decide (x₂ = u) = d₄
  generalize decide (x₃ = a) = d₅; generalize decide (x₄ = b) = d₆
  generalize decide (x₃ = b) = d₇; generalize decide (x₄ = a) = d₈
  cases d₁ <;> cases d₂ <;> cases d₃ <;> cases d₄ <;> cases d₅ <;> cases d₆ <;> cases d₇ <;>
    cases d₈ <;> rfl

include hHU hHV hHA hHB in
private theorem single_reaches {n : ℕ} (hN : r.N = e n)
    (q₁ : (e x₁).length ≤ Q) (q₂ : (e x₂).length ≤ Q) (q₃ : (e x₃).length ≤ Q)
    (q₄ : (e x₄).length ≤ Q) :
    Reaches (.t .lu (.loop false)) (7 * (4 * Q + 5)) r.stk
      (cond (single n (x₁, x₂, x₃, x₄)) (cond (link (x₁, x₂, x₃, x₄)) .ic .ih) .no) := by
  have z₁ : r.stk .S1 = [] := rfl
  have z₂ : r.stk .S2 = [] := rfl
  have ic0 : Reaches .ic 0 r.stk .ic := reaches_self _
  have ih0 : Reaches .ih 0 r.stk .ih := reaches_self _
  have no0 : Reaches .no 0 r.stk .no := reaches_self _
  have Rau := raw_step (s := .au) (B := 0) rfl hHA hHU z₁ z₂ q₃ ic0 no0
  have Rbu := raw_step (s := .bu) (B := 1 * (4 * Q + 5)) rfl hHB hHU z₁ z₂ q₄
    (Rau.mono (by omega)) (ih0.mono (by omega))
  have Rbv := raw_step (s := .bv) (B := 1 * (4 * Q + 5)) rfl hHB hHV z₁ z₂ q₄
    (ic0.mono (by omega)) (no0.mono (by omega))
  have Rav := raw_step (s := .av) (B := 2 * (4 * Q + 5)) rfl hHA hHV z₁ z₂ q₃
    (Rbv.mono (by omega)) (Rbu.mono (by omega))
  have Rnuv := raw_step (s := .nuv) (B := 3 * (4 * Q + 5)) rfl hHU hHV z₁ z₂ q₁
    (no0.mono (by omega)) (Rav.mono (by omega))
  have Rlv := lt_step (s := .lv) (B := 4 * (4 * Q + 5)) rfl hHV hN z₁ z₂ q₂
    (Rnuv.mono (by omega)) (no0.mono (by omega))
  have Rlu := lt_step (s := .lu) (B := 5 * (4 * Q + 5)) rfl hHU hN z₁ z₂ q₁
    (Rlv.mono (by omega)) (no0.mono (by omega))
  refine (Rlu.mono (by omega)).congr ?_
  simp only [single, link, bne, beq_eq_decide, Bool.cond_eq_ite]
  generalize decide (x₁ < n) = d₁; generalize decide (x₂ < n) = d₂
  generalize decide (x₁ = x₂) = d₃; generalize decide (x₃ = x₂) = d₄
  generalize decide (x₄ = x₂) = d₅; generalize decide (x₄ = x₁) = d₆
  generalize decide (x₃ = x₁) = d₇
  cases d₁ <;> cases d₂ <;> cases d₃ <;> cases d₄ <;> cases d₅ <;> cases d₆ <;> cases d₇ <;> rfl

end Chains

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

/-!
## Runs of the check phase: moving records and the counter
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Stk moveAll mvBlk moveAll_run mvBlk_run)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (K F src hold tmp TL Kind
  Regs update_stk set_stk_self set_stk_ne stk_S1 src_ne hold_ne tmp_ne restoreRegs)

local notation "e" => Computability.encodeNat

private theorem RunLe.of_eq' {B : ℕ} {c d d' : TM2.Cfg (fun _ : K => Bool) Lab Bool}
    (h : RunLe prog B c d) (hd : d = d') : RunLe prog B c d' := hd ▸ h

private theorem moveAll_regs {l next : Lab} {a b : K} (hp : prog l = moveAll a b l next)
    (hab : a ≠ b) (ha₁ : a ≠ .S1) (ha₂ : a ≠ .S2) (hb₁ : b ≠ .S1) (hb₂ : b ≠ .S2) (r : Regs)
    (v : Bool) :
    ∃ v', Run prog ((r.stk a).length + 1) ⟨some l, v, r.stk⟩
      ⟨some next, v', ((r.set a []).set b ((r.stk a).reverse ++ r.stk b)).stk⟩ := by
  obtain ⟨v', hr⟩ := moveAll_run hp hab v r.stk
  refine ⟨v', ?_⟩
  rwa [update_stk r a ha₁ ha₂, show r.stk b = (r.set a []).stk b from
    (set_stk_ne r a b (Ne.symm hab) []).symm, update_stk _ b hb₁ hb₂,
    ← show r.stk b = (r.set a []).stk b from (set_stk_ne r a b (Ne.symm hab) []).symm] at hr

private theorem mvBlk_regs {l next : Lab} {a b : K} (hp : prog l = mvBlk a b l next) (hab : a ≠ b)
    (ha₁ : a ≠ .S1) (ha₂ : a ≠ .S2) (hb₁ : b ≠ .S1) (hb₂ : b ≠ .S2) (r : Regs) {q rest : List Bool}
    (hq : r.stk a = delimit q ++ rest) (v : Bool) :
    ∃ v', Run prog (q.length + 1) ⟨some l, v, r.stk⟩
      ⟨some next, v', ((r.set a rest).set b ((delimit q).reverse ++ r.stk b)).stk⟩ := by
  obtain ⟨v', hr⟩ := mvBlk_run hp hab q rest v r.stk hq
  refine ⟨v', ?_⟩
  rwa [update_stk r a ha₁ ha₂, show r.stk b = (r.set a rest).stk b from
    (set_stk_ne r a b (Ne.symm hab) rest).symm, update_stk _ b hb₁ hb₂,
    ← show r.stk b = (r.set a rest).stk b from (set_stk_ne r a b (Ne.symm hab) rest).symm] at hr

private theorem read_regs {i : F} (r : Regs) {q rest : List Bool}
    (hq : r.stk (src i) = delimit q ++ rest) (v : Bool) :
    ∃ v' S', Run prog (q.length + 1) ⟨some (.cp i), v, r.stk⟩ ⟨some (.cq i), v', S'⟩ ∧
      S' = update (r.set (src i) rest).stk .S1 q.reverse := by
  have hne : src i ≠ .S1 := by cases i <;> decide
  obtain ⟨S', hr, ha, hb, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
    (M := prog) (a := src i) (b := .S1) (d := fun x => some x) (g := id) (self := .cp i)
    (good := .cq i) (bad := .no) rfl hne id (fun _ => rfl) q rest v r.stk (by simpa using hq)
  refine ⟨false, S', hr, ?_⟩
  funext k
  by_cases h₁ : k = .S1
  · subst h₁; simp [hb, stk_S1]
  · by_cases h₂ : k = src i
    · subst h₂
      rw [ha, update_of_ne h₁, set_stk_self _ _ hne (by cases i <;> decide)]
    · rw [hk k h₂ h₁, update_of_ne h₁, set_stk_ne _ _ _ h₂]

/-- The label after copying field `i`. -/
private def cpNext (i : F) : Lab := match i.next with
  | some j => .cp j
  | none => .t .lu (.loop false)

private theorem copy_one (i : F) (r : Regs) {q rest : List Bool}
    (hq : r.stk (src i) = delimit q ++ rest) (v : Bool) :
    ∃ v', RunLe prog (2 * q.length + 3) ⟨some (.cp i), v, r.stk⟩
      ⟨some (cpNext i), v', ((r.set (src i) rest).set (hold i) (q ++ r.stk (hold i))).stk⟩ := by
  obtain ⟨v₁, S', r₁, hS'⟩ := read_regs r hq v
  obtain ⟨hs₁, hs₂⟩ := src_ne i
  obtain ⟨hh₁, hh₂, hh₃, -⟩ := hold_ne i
  obtain ⟨v₂, r₂⟩ := moveAll_run (M := prog) (self := .cq i) (next := cpNext i) (a := .S1)
    (b := hold i) rfl (Ne.symm hh₁) v₁ S'
  subst hS'
  have hl : (update (r.set (src i) rest).stk K.S1 q.reverse K.S1).length = q.length := by simp
  refine ⟨v₂, RunLe.of_eq' ((r₁.trans r₂).le (by rw [hl]; omega)) ?_⟩
  congr 1
  funext k
  by_cases k₁ : k = hold i
  · subst k₁
    simp [update_of_ne hh₁, set_stk_self _ _ hh₁ hh₂, set_stk_ne _ _ _ hh₃]
  · rw [update_of_ne k₁]
    by_cases k₂ : k = .S1
    · subst k₂; rw [update_self]; rfl
    · rw [update_of_ne k₂, update_of_ne k₂, set_stk_ne _ _ _ k₁]

private theorem copy_all (r : Regs) {pu pv pa pb RU RV RA RB : List Bool}
    (hU : r.U = delimit pu ++ RU) (hV : r.V = delimit pv ++ RV) (hA : r.A = delimit pa ++ RA)
    (hB : r.B = delimit pb ++ RB) (v : Bool) :
    ∃ v', RunLe prog (2 * (pu.length + pv.length + pa.length + pb.length) + 12)
      ⟨some (.cp .u), v, r.stk⟩ ⟨some (.t .lu (.loop false)), v',
        { r with
            U := RU, V := RV, A := RA, B := RB, HU := pu ++ r.HU, HV := pv ++ r.HV
            HA := pa ++ r.HA, HB := pb ++ r.HB }.stk⟩ := by
  let r₁ := (r.set .U RU).set .HU (pu ++ r.HU)
  let r₂ := (r₁.set .V RV).set .HV (pv ++ r.HV)
  let r₃ := (r₂.set .A RA).set .HA (pa ++ r.HA)
  obtain ⟨v₁, h₁⟩ := copy_one .u r (q := pu) (rest := RU) hU v
  obtain ⟨v₂, h₂⟩ := copy_one .v r₁ (q := pv) (rest := RV) hV v₁
  obtain ⟨v₃, h₃⟩ := copy_one .a r₂ (q := pa) (rest := RA) hA v₂
  obtain ⟨v₄, h₄⟩ := copy_one .b r₃ (q := pb) (rest := RB) hB v₃
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  exact ⟨v₄, h.mono (by omega)⟩

/-- The label after moving field `i`. -/
private def mvNext (i : F) : Lab := match i.next with
  | some j => .mv j
  | none => .ih

private theorem mv_one (i : F) (r : Regs) {q rest : List Bool}
    (hq : r.stk (src i) = delimit q ++ rest) (v : Bool) :
    ∃ v', RunLe prog (q.length + 1) ⟨some (.mv i), v, r.stk⟩
      ⟨some (mvNext i), v', ((r.set (src i) rest).set (tmp i)
        ((delimit q).reverse ++ r.stk (tmp i))).stk⟩ := by
  obtain ⟨hs₁, hs₂⟩ := src_ne i
  obtain ⟨ht₁, ht₂, ht₃⟩ := tmp_ne i
  obtain ⟨v', h⟩ := mvBlk_regs (l := .mv i) (next := mvNext i) rfl (Ne.symm ht₃) hs₁ hs₂ ht₁ ht₂
    r hq v
  exact ⟨v', h.le le_rfl⟩

private theorem mv_all (r : Regs) {pu pv pa pb RU RV RA RB : List Bool}
    (hU : r.U = delimit pu ++ RU) (hV : r.V = delimit pv ++ RV) (hA : r.A = delimit pa ++ RA)
    (hB : r.B = delimit pb ++ RB) (v : Bool) :
    ∃ v', RunLe prog (pu.length + pv.length + pa.length + pb.length + 4)
      ⟨some (.mv .u), v, r.stk⟩ ⟨some .ih, v',
        { r with
            U := RU, V := RV, A := RA, B := RB
            TU := (delimit pu).reverse ++ r.TU, TV := (delimit pv).reverse ++ r.TV
            TA := (delimit pa).reverse ++ r.TA, TB := (delimit pb).reverse ++ r.TB }.stk⟩ := by
  let r₁ := (r.set .U RU).set .TU ((delimit pu).reverse ++ r.TU)
  let r₂ := (r₁.set .V RV).set .TV ((delimit pv).reverse ++ r.TV)
  let r₃ := (r₂.set .A RA).set .TA ((delimit pa).reverse ++ r.TA)
  obtain ⟨v₁, h₁⟩ := mv_one .u r (q := pu) (rest := RU) hU v
  obtain ⟨v₂, h₂⟩ := mv_one .v r₁ (q := pv) (rest := RV) hV v₁
  obtain ⟨v₃, h₃⟩ := mv_one .a r₂ (q := pa) (rest := RA) hA v₂
  obtain ⟨v₄, h₄⟩ := mv_one .b r₃ (q := pb) (rest := RB) hB v₃
  have h := ((h₁.trans h₂).trans h₃).trans h₄
  exact ⟨v₄, h.mono (by omega)⟩

/-- The label after restoring field `i`. -/
private def rsNext (i : F) : Lab := match i.next with
  | some j => .rs j
  | none => .cl .u

/-- The label after clearing field `i`. -/
private def clNext (i : F) : Lab := match i.next with
  | some j => .cl j
  | none => .oh

private theorem rs_one (i : F) (r : Regs) (v : Bool) :
    ∃ v', RunLe prog ((r.stk (tmp i)).length + 1) ⟨some (.rs i), v, r.stk⟩
      ⟨some (rsNext i), v', ((r.set (tmp i) []).set (src i)
        ((r.stk (tmp i)).reverse ++ r.stk (src i))).stk⟩ := by
  obtain ⟨hs₁, hs₂⟩ := src_ne i
  obtain ⟨ht₁, ht₂, ht₃⟩ := tmp_ne i
  obtain ⟨v', h⟩ := moveAll_regs (l := .rs i) (next := rsNext i) rfl ht₃ ht₁ ht₂ hs₁ hs₂ r v
  exact ⟨v', h.le le_rfl⟩

private theorem cl_one (i : F) (r : Regs) (v : Bool) :
    ∃ v', RunLe prog ((r.stk (hold i)).length + 1) ⟨some (.cl i), v, r.stk⟩
      ⟨some (clNext i), v', ((r.set (hold i) []).set .Z
        ((r.stk (hold i)).reverse ++ r.Z)).stk⟩ := by
  obtain ⟨hh₁, hh₂, -, hh₄⟩ := hold_ne i
  obtain ⟨v', h⟩ := moveAll_regs (l := .cl i) (next := clNext i) rfl hh₄ hh₁ hh₂ (by decide)
    (by decide) r v
  exact ⟨v', h.le le_rfl⟩

private theorem restore_all (r : Regs) (v : Bool) :
    ∃ v', RunLe prog (r.TU.length + r.TV.length + r.TA.length + r.TB.length + r.HU.length +
        r.HV.length + r.HA.length + r.HB.length + 8) ⟨some (.rs .u), v, r.stk⟩
        ⟨some .oh, v', (restoreRegs r).stk⟩ := by
  obtain ⟨N, Kc, U, V, A, B, HU, HV, HA, HB, TU, TV, TA, TB, Z⟩ := r
  obtain ⟨v₁, h₁⟩ := rs_one .u ⟨N, Kc, U, V, A, B, HU, HV, HA, HB, TU, TV, TA, TB, Z⟩ v
  obtain ⟨v₂, h₂⟩ := rs_one .v
    ⟨N, Kc, TU.reverse ++ U, V, A, B, HU, HV, HA, HB, [], TV, TA, TB, Z⟩ v₁
  obtain ⟨v₃, h₃⟩ := rs_one .a
    ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, A, B, HU, HV, HA, HB, [], [], TA, TB, Z⟩ v₂
  obtain ⟨v₄, h₄⟩ := rs_one .b ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, TA.reverse ++ A, B,
    HU, HV, HA, HB, [], [], [], TB, Z⟩ v₃
  obtain ⟨v₅, h₅⟩ := cl_one .u ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, TA.reverse ++ A,
    TB.reverse ++ B, HU, HV, HA, HB, [], [], [], [], Z⟩ v₄
  obtain ⟨v₆, h₆⟩ := cl_one .v ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, TA.reverse ++ A,
    TB.reverse ++ B, [], HV, HA, HB, [], [], [], [], HU.reverse ++ Z⟩ v₅
  obtain ⟨v₇, h₇⟩ := cl_one .a ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, TA.reverse ++ A,
    TB.reverse ++ B, [], [], HA, HB, [], [], [], [], HV.reverse ++ (HU.reverse ++ Z)⟩ v₆
  obtain ⟨v₈, h₈⟩ := cl_one .b ⟨N, Kc, TU.reverse ++ U, TV.reverse ++ V, TA.reverse ++ A,
    TB.reverse ++ B, [], [], [], HB, [], [], [], [], HA.reverse ++ (HV.reverse ++ (HU.reverse ++
    Z))⟩ v₇
  have h := (((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇).trans h₈)
  refine ⟨v₈, h.mono (le_of_eq ?_)⟩
  simp only [Regs.stk, tmp, hold]
  omega

/-- The counter step: the increment turns `Kc = e k` into `e (k + 1)` and goes on to the inner
loop. -/
private theorem incr_regs (r : Regs) {k : ℕ} (hK : r.Kc = e k) (v : Bool) :
    ∃ v', RunLe prog (2 * (e k).length + 4) ⟨some .ic, v, r.stk⟩
      ⟨some .ih, v', (r.set .Kc (e (k + 1))).stk⟩ := by
  obtain ⟨v', h⟩ := incr_full (M := prog) (self := .ic) (back := .ib) (next := .ih) (c := .Kc)
    (t := .S1) rfl rfl (by decide) (p := e k) (S := r.stk) hK rfl v
  rw [incrBits_encodeNat, update_stk r .Kc (by decide) (by decide)] at h
  exact ⟨v', h⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

/-!
## Runs of the check phase: the inner loop
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification (Stk innerP pairOk)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (K F src hold tmp TL Kind
  Regs be_ne_nil)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

local notation "e" => Computability.encodeNat

private theorem inner_run (N Kc HU HV HA HB Z : List Bool) (x₁ x₂ x₃ x₄ Q : ℕ) (hHU : HU = e x₁)
    (hHV : HV = e x₂) (hHA : HA = e x₃) (hHB : HB = e x₄) :
    ∀ (us vs as bs : List ℕ) (TU TV TA TB : List Bool), us.length = vs.length →
      as.length = bs.length → (∀ y ∈ us ++ vs ++ as ++ bs, (e y).length ≤ Q) → ∀ v,
      ∃ v' S', RunLe prog (us.length * (44 * Q + 56) + 2)
        ⟨some .ih, v, (⟨N, Kc, bitEncode us, bitEncode vs, bitEncode as, bitEncode bs,
          HU, HV, HA, HB, TU, TV, TA, TB, Z⟩ : Regs).stk⟩
        ⟨some (cond (innerP (x₁, x₂, x₃, x₄) us vs as bs) (.rs .u) .no), v', S'⟩ ∧
        (innerP (x₁, x₂, x₃, x₄) us vs as bs = true → ∃ U' V' A' B' TU' TV' TA' TB',
          S' = (⟨N, Kc, U', V', A', B', HU, HV, HA, HB, TU', TV', TA', TB', Z⟩ : Regs).stk ∧
          TU'.reverse ++ U' = TU.reverse ++ bitEncode us ∧
          TV'.reverse ++ V' = TV.reverse ++ bitEncode vs ∧
          TA'.reverse ++ A' = TA.reverse ++ bitEncode as ∧
          TB'.reverse ++ B' = TB.reverse ++ bitEncode bs) := by
  intro us
  induction us with
  | nil =>
    intro vs as bs TU TV TA TB _ _ _ v
    obtain ⟨v', r⟩ := peek_em (l := .ih) (k := .U) (ne := .ih2) (em := .rs .u) rfl v
      (S := (⟨N, Kc, bitEncode ([] : List ℕ), bitEncode vs, bitEncode as, bitEncode bs,
          HU, HV, HA, HB, TU, TV, TA, TB, Z⟩ : Regs).stk) rfl
    exact ⟨v', _, r.mono (by omega), fun _ => ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons u us ih =>
    intro vs as bs TU TV TA TB hl₁ hl₂ hq v
    obtain ⟨v₀, vs, rfl⟩ : ∃ v₀ vs', vs = v₀ :: vs' := by
      cases vs with
      | nil => simp at hl₁
      | cons v₀ vs' => exact ⟨v₀, vs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁
    obtain ⟨v₁, r₁⟩ := peek_ne (l := .ih) (k := .U) (ne := .ih2) (em := .rs .u) rfl v
      (S := (⟨N, Kc, bitEncode (u :: us), bitEncode (v₀ :: vs), bitEncode as, bitEncode bs,
          HU, HV, HA, HB, TU, TV, TA, TB, Z⟩ : Regs).stk) (be_ne_nil (List.cons_ne_nil u us))
    rcases as with _ | ⟨a, as⟩
    · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl₂.symm)
      subst hbs
      obtain ⟨v₂, r₂⟩ := peek_em (l := .ih2) (k := .A) (ne := .t .e1 (.loop false))
        (em := .rs .u) rfl v₁ (S := (⟨N, Kc, bitEncode (u :: us), bitEncode (v₀ :: vs),
          bitEncode ([] : List ℕ), bitEncode ([] : List ℕ), HU, HV, HA, HB, TU, TV, TA, TB,
          Z⟩ : Regs).stk) rfl
      exact ⟨v₂, _, (r₁.trans r₂).mono (Nat.le_add_left 2 _),
        fun _ => ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
        cases bs with
        | nil => simp at hl₂
        | cons b bs' => exact ⟨b, bs', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₂
      let R₀ : Regs := ⟨N, Kc, bitEncode (u :: us), bitEncode (v₀ :: vs), bitEncode (a :: as),
        bitEncode (b :: bs), HU, HV, HA, HB, TU, TV, TA, TB, Z⟩
      obtain ⟨v₂, r₂⟩ := peek_ne (l := .ih2) (k := .A) (ne := .t .e1 (.loop false))
        (em := .rs .u) rfl v₁ (S := R₀.stk) (be_ne_nil (List.cons_ne_nil a as))
      have hQ : ∀ y, y = u ∨ y = v₀ ∨ y = a ∨ y = b → (e y).length ≤ Q := by
        intro y hy
        apply hq
        simp only [List.mem_append, List.mem_cons]
        tauto
      obtain ⟨v₃, r₃⟩ := pair_reaches (r := R₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (x₄ := x₄)
        hHU hHV hHA hHB (bitEncode_cons u us) (bitEncode_cons v₀ vs) (bitEncode_cons a as)
        (bitEncode_cons b bs)
        (hQ u (by simp)) (hQ v₀ (by simp)) (hQ a (by simp)) (hQ b (by simp)) v₂
      have hin : innerP (x₁, x₂, x₃, x₄) (u :: us) (v₀ :: vs) (a :: as) (b :: bs) =
          (pairOk (x₁, x₂, x₃, x₄) (u, v₀, a, b) && innerP (x₁, x₂, x₃, x₄) us vs as bs) := rfl
      cases hpo : pairOk (x₁, x₂, x₃, x₄) (u, v₀, a, b)
      · rw [hpo] at r₃
        rw [hin, hpo]
        refine ⟨v₃, _, ((r₁.trans r₂).trans r₃).mono ?_, fun h => by simp at h⟩
        have : (us.length + 1) * (44 * Q + 56) = us.length * (44 * Q + 56) + (44 * Q + 56) := by
            rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons]
        omega
      · rw [hpo] at r₃
        obtain ⟨v₄, r₄⟩ := mv_all R₀ (pu := e u) (pv := e v₀) (pa := e a) (pb := e b)
          (RU := bitEncode us) (RV := bitEncode vs) (RA := bitEncode as) (RB := bitEncode bs)
          (bitEncode_cons u us) (bitEncode_cons v₀ vs) (bitEncode_cons a as)
          (bitEncode_cons b bs) v₃
        have hq' : ∀ y ∈ us ++ vs ++ as ++ bs, (e y).length ≤ Q := by
          intro y hy
          apply hq
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          tauto
        obtain ⟨v₅, S', r₅, hS'⟩ := ih vs as bs ((delimit (e u)).reverse ++ TU)
          ((delimit (e v₀)).reverse ++ TV) ((delimit (e a)).reverse ++ TA)
          ((delimit (e b)).reverse ++ TB) hl₁ hl₂ hq' v₄
        rw [hin, hpo, Bool.true_and]
        refine ⟨v₅, S', (((r₁.trans r₂).trans r₃).trans (r₄.trans r₅)).mono ?_, fun h => ?_⟩
        · have : (us.length + 1) * (44 * Q + 56) = us.length * (44 * Q + 56) + (44 * Q + 56) := by
            rw [Nat.add_mul, Nat.one_mul]
          have := hQ u (by simp); have := hQ v₀ (by simp)
          have := hQ a (by simp); have := hQ b (by simp)
          simp only [List.length_cons]
          omega
        · obtain ⟨U', V', A', B', TU', TV', TA', TB', h₀, h₁, h₂, h₃, h₄⟩ := hS' h
          refine ⟨U', V', A', B', TU', TV', TA', TB', h₀, ?_, ?_, ?_, ?_⟩
          · rw [h₁]; simp [bitEncode_cons]
          · rw [h₂]; simp [bitEncode_cons]
          · rw [h₃]; simp [bitEncode_cons]
          · rw [h₄]; simp [bitEncode_cons]

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

/-!
## Runs of the check phase: the outer loop and the whole phase
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (Stk innerP ltSer_false_encodeNat)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (K F src hold tmp TL Kind
  Regs be_ne_nil restoreRegs wt enc_le_be initRegs checkBound)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

local notation "e" => Computability.encodeNat

private theorem e_succ_length_le (c : ℕ) : (e (c + 1)).length ≤ (e c).length + 1 := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  apply Nat.size_le.2
  have := Nat.lt_size_self c
  rw [pow_succ]
  omega

private theorem outer_run (n Q L : ℕ) (hQL : Q ≤ L) :
    ∀ (c : ℕ) (us vs as bs : List ℕ) (Z : List Bool), us.length = vs.length →
      as.length = bs.length → (∀ y ∈ us ++ vs ++ as ++ bs, (e y).length ≤ Q) →
      wt us vs as bs ≤ L → (e c).length + us.length ≤ L → ∀ v,
      ∃ v' S', RunLe prog ((us.length + 1) * (200 * (L + 1) * (L + 1)))
        ⟨some .oh, v, (⟨e n, e c, bitEncode us, bitEncode vs, bitEncode as, bitEncode bs,
          [], [], [], [], [], [], [], [], Z⟩ : Regs).stk⟩
        ⟨some (cond (outerP n c us vs as bs) .yes .no), v', S'⟩ := by
  have hP : 0 < 200 * (L + 1) * (L + 1) := by positivity
  intro c us
  induction us generalizing c with
  | nil =>
    intro vs as bs Z _ hl₂ _ _ hc v
    obtain ⟨v₁, r₁⟩ := peek_em (l := .oh) (k := .U) (ne := .oh3) (em := .oh2) rfl v
      (S := (⟨e n, e c, bitEncode ([] : List ℕ), bitEncode vs, bitEncode as, bitEncode bs,
          [], [], [], [], [], [], [], [], Z⟩ : Regs).stk) rfl
    rcases as with _ | ⟨a, as⟩
    · obtain ⟨v₂, r₂⟩ := peek_em (l := .oh2) (k := .A) (ne := .no) (em := .t .fin (.loop false))
        rfl v₁ (S := (⟨e n, e c, bitEncode ([] : List ℕ), bitEncode vs, bitEncode ([] : List ℕ),
          bitEncode bs, [], [], [], [], [], [], [], [], Z⟩ : Regs).stk) rfl
      obtain ⟨v₃, r₃⟩ := test_lt (s := .fin) rfl (p := e c) (q := e n)
        (S := (⟨e n, e c, bitEncode ([] : List ℕ), bitEncode vs, bitEncode ([] : List ℕ),
          bitEncode bs, [], [], [], [], [], [], [], [], Z⟩ : Regs).stk) rfl rfl rfl rfl v₂
      rw [ltSer_false_encodeNat] at r₃
      have hout : Site.out .fin (decide (c < n)) = cond (outerP n c [] vs [] bs) .yes .no := by
        by_cases h : c < n
        · have h' : ¬ n ≤ c := by omega
          simp [Site.out, outerP, h, h']
        · have h' : n ≤ c := by omega
          simp [Site.out, outerP, h, h']
      rw [hout] at r₃
      refine ⟨v₃, _, ((r₁.trans r₂).trans r₃).mono ?_⟩
      simp only [List.length_nil] at hc ⊢
      nlinarith
    · obtain ⟨v₂, r₂⟩ := peek_ne (l := .oh2) (k := .A) (ne := .no) (em := .t .fin (.loop false))
        rfl v₁ (S := (⟨e n, e c, bitEncode ([] : List ℕ), bitEncode vs, bitEncode (a :: as),
          bitEncode bs, [], [], [], [], [], [], [], [], Z⟩ : Regs).stk)
        (be_ne_nil (List.cons_ne_nil a as))
      exact ⟨v₂, _, (r₁.trans r₂).mono (by simp only [List.length_nil]; nlinarith)⟩
  | cons u us ih =>
    intro vs as bs Z hl₁ hl₂ hq hw hc v
    obtain ⟨v₀, vs, rfl⟩ : ∃ v₀ vs', vs = v₀ :: vs' := by
      cases vs with
      | nil => simp at hl₁
      | cons v₀ vs' => exact ⟨v₀, vs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁
    obtain ⟨v₁, r₁⟩ := peek_ne (l := .oh) (k := .U) (ne := .oh3) (em := .oh2) rfl v
      (S := (⟨e n, e c, bitEncode (u :: us), bitEncode (v₀ :: vs), bitEncode as, bitEncode bs,
          [], [], [], [], [], [], [], [], Z⟩ : Regs).stk) (be_ne_nil (List.cons_ne_nil u us))
    rcases as with _ | ⟨a, as⟩
    · obtain ⟨v₂, r₂⟩ := peek_em (l := .oh3) (k := .A) (ne := .cp .u) (em := .no) rfl v₁
        (S := (⟨e n, e c, bitEncode (u :: us), bitEncode (v₀ :: vs), bitEncode ([] : List ℕ),
          bitEncode bs, [], [], [], [], [], [], [], [], Z⟩ : Regs).stk) rfl
      exact ⟨v₂, _, (r₁.trans r₂).mono (by simp; nlinarith)⟩
    · obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
        cases bs with
        | nil => simp at hl₂
        | cons b bs' => exact ⟨b, bs', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₂
      let R₀ : Regs := ⟨e n, e c, bitEncode (u :: us), bitEncode (v₀ :: vs), bitEncode (a :: as),
        bitEncode (b :: bs), [], [], [], [], [], [], [], [], Z⟩
      obtain ⟨v₂, r₂⟩ := peek_ne (l := .oh3) (k := .A) (ne := .cp .u) (em := .no) rfl v₁
        (S := R₀.stk) (be_ne_nil (List.cons_ne_nil a as))
      have hQ : ∀ y, y = u ∨ y = v₀ ∨ y = a ∨ y = b → (e y).length ≤ Q := by
        intro y hy
        apply hq
        simp only [List.mem_append, List.mem_cons]
        tauto
      have hq' : ∀ y ∈ us ++ vs ++ as ++ bs, (e y).length ≤ Q := by
        intro y hy
        apply hq
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        tauto
      have qu := hQ u (by simp); have qv := hQ v₀ (by simp)
      have qa := hQ a (by simp); have qb := hQ b (by simp)
      obtain ⟨v₃, r₃⟩ := copy_all R₀ (pu := e u) (pv := e v₀) (pa := e a) (pb := e b)
        (RU := bitEncode us) (RV := bitEncode vs) (RA := bitEncode as) (RB := bitEncode bs)
        (bitEncode_cons u us) (bitEncode_cons v₀ vs) (bitEncode_cons a as)
        (bitEncode_cons b bs) v₂
      let R₁ : Regs := { R₀ with
          U := bitEncode us, V := bitEncode vs, A := bitEncode as, B := bitEncode bs
          HU := e u ++ R₀.HU, HV := e v₀ ++ R₀.HV, HA := e a ++ R₀.HA, HB := e b ++ R₀.HB }
      obtain ⟨v₄, r₄⟩ := single_reaches (x₁ := u) (x₂ := v₀) (x₃ := a) (x₄ := b) (Q := Q)
        (r := R₁) (List.append_nil _) (List.append_nil _) (List.append_nil _) (List.append_nil _)
        (n := n) rfl qu qv qa qb v₃
      have hwt : wt (u :: us) (v₀ :: vs) (a :: as) (b :: bs) =
          wt us vs as bs + (2 * (e u).length + 1) + (2 * (e v₀).length + 1) +
            (2 * (e a).length + 1) + (2 * (e b).length + 1) := by
        simp [wt, bitEncode_cons]; omega
      have hml : us.length ≤ L := by
        have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
          (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode us)
        simp only [wt] at hwt hw
        omega
      have hcL : (e c).length ≤ L := by
        simp only [List.length_cons] at hc
        omega
      have hout : outerP n c (u :: us) (v₀ :: vs) (a :: as) (b :: bs) =
          (single n (u, v₀, a, b) && innerP (u, v₀, a, b) us vs as bs &&
            outerP n (if link (u, v₀, a, b) then c + 1 else c) us vs as bs) := rfl
      have hPa : us.length * (44 * Q + 56) ≤ L * (44 * L + 56) :=
        Nat.mul_le_mul hml (by omega)
      have hsplit : (us.length + 1 + 1) * (200 * (L + 1) * (L + 1)) =
          (us.length + 1) * (200 * (L + 1) * (L + 1)) + 200 * (L + 1) * (L + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hbig : L * (44 * L + 56) + 45 * L + 120 ≤ 200 * (L + 1) * (L + 1) := by nlinarith
      cases hs : single n (u, v₀, a, b)
      · rw [hs] at r₄
        rw [hout, hs]
        refine ⟨v₄, _, (((r₁.trans r₂).trans r₃).trans r₄).mono ?_⟩
        simp only [List.length_cons]
        nlinarith
      · rw [hs] at r₄
        obtain ⟨c', hc', v₅, r₅⟩ : ∃ c', c' = (if link (u, v₀, a, b) then c + 1 else c) ∧
            ∃ v', RunLe prog (2 * L + 4) ⟨some (cond (link (u, v₀, a, b)) .ic .ih), v₄, R₁.stk⟩
              ⟨some .ih, v', (R₁.set .Kc (e c')).stk⟩ := by
          cases hl : link (u, v₀, a, b)
          · exact ⟨c, by simp, v₄, RunLe.refl _ _ |>.mono (Nat.zero_le _)⟩
          · obtain ⟨v', h⟩ := incr_regs R₁ (k := c) rfl v₄
            exact ⟨c + 1, by simp, v', h.mono (by omega)⟩
        have hc'L : (e c').length + us.length ≤ L := by
          have := e_succ_length_le c
          simp only [List.length_cons] at hc
          rw [hc']
          split_ifs <;> omega
        obtain ⟨v₆, S', r₆, hS'⟩ := inner_run (e n) (e c') (e u ++ []) (e v₀ ++ []) (e a ++ [])
          (e b ++ []) Z u v₀ a b Q (List.append_nil _) (List.append_nil _) (List.append_nil _)
          (List.append_nil _) us vs as bs [] [] [] [] hl₁ hl₂ hq' v₅
        cases hi : innerP (u, v₀, a, b) us vs as bs
        · rw [hi] at r₆
          rw [hout, hs, hi]
          refine ⟨v₆, _, (((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).mono ?_⟩
          simp only [List.length_cons]
          nlinarith
        · rw [hi] at r₆
          obtain ⟨U', V', A', B', TU', TV', TA', TB', h₀, h₁, h₂, h₃, h₄⟩ := hS' hi
          subst h₀
          simp only [List.reverse_nil, List.nil_append] at h₁ h₂ h₃ h₄
          obtain ⟨v₇, r₇⟩ := restore_all ⟨e n, e c', U', V', A', B', e u ++ [], e v₀ ++ [],
            e a ++ [], e b ++ [], TU', TV', TA', TB', Z⟩ v₆
          have hR : restoreRegs ⟨e n, e c', U', V', A', B', e u ++ [], e v₀ ++ [],
              e a ++ [], e b ++ [], TU', TV', TA', TB', Z⟩ = ⟨e n, e c', bitEncode us,
              bitEncode vs, bitEncode as, bitEncode bs, [], [], [], [], [], [], [], [],
              (e b ++ []).reverse ++ ((e a ++ []).reverse ++ ((e v₀ ++ []).reverse ++
                ((e u ++ []).reverse ++ Z)))⟩ := by
            simp only [restoreRegs, h₁, h₂, h₃, h₄]
          rw [hR] at r₇
          obtain ⟨v₈, S'', r₈⟩ :=
            ih c' vs as bs _ hl₁ hl₂ hq' (by simp only [wt] at hwt hw ⊢; omega) hc'L v₇
          rw [hout, hs, hi, Bool.true_and, Bool.true_and, ← hc']
          refine ⟨v₈, S'', ((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).trans
            (r₇.trans r₈)).mono ?_⟩
          have l₁ := congrArg List.length h₁; have l₂ := congrArg List.length h₂
          have l₃ := congrArg List.length h₃; have l₄ := congrArg List.length h₄
          simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero,
            List.length_cons] at l₁ l₂ l₃ l₄ ⊢
          simp only [wt] at hwt hw
          omega

private theorem check_run (n K : ℕ) (us vs as bs : List ℕ) (hl₁ : us.length = vs.length)
    (hl₂ : as.length = bs.length) (v : Bool) :
    ∃ v' S', RunLe prog (checkBound (wt us vs as bs + (e K).length)) ⟨some .oh, v,
      (initRegs n K us vs as bs).stk⟩ ⟨some (cond (checkP n K us vs as bs) .yes .no), v', S'⟩ := by
  have hq : ∀ y ∈ us ++ vs ++ as ++ bs, (e y).length ≤ wt us vs as bs := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with ((hy | hy) | hy) | hy
    · have := enc_le_be hy; simp only [wt]; omega
    · have := enc_le_be hy; simp only [wt]; omega
    · have := enc_le_be hy; simp only [wt]; omega
    · have := enc_le_be hy; simp only [wt]; omega
  have hml : us.length ≤ wt us vs as bs := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
      (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode us); simp only [wt]; omega
  generalize hW : wt us vs as bs = W at hq hml ⊢
  generalize hk : (e K).length = k
  have ro := outer_run n W (W + k) (by omega) K us vs as bs [] hl₁ hl₂ hq (by omega)
    (by omega) v
  obtain ⟨v', S', r⟩ := ro
  have hmono : (us.length + 1) * (200 * (W + k + 1) * (W + k + 1)) ≤
      (W + k + 1) * (200 * (W + k + 1) * (W + k + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨v', S', r.mono ?_⟩
  unfold checkBound
  exact hmono.trans (Nat.le_add_right _ _)

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Check

/-!
## The DOMINATING SET verifier machine

The verifier component decodes `x` (the canonical encoding of `n × E × K`) with the existing pair
splitter, Nat normalizer and Nat-pair list projector, decodes the witness `w` (a list of color
pairs) with the projector, and runs the check phase `Check.prog` on the canonical results. Its
stacks and embeddings are those of the GRAPH COLORING verifier
(`GraphColoring.Verification.Top`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top
  (TK s1E s2E n1E n2E itE wiE ckE tst)

/-- The labels: the six decoding phases, the check phase, and the outcomes. -/
private inductive TL | s1 (l : PairSplit.Lab) | n1 (l : NormalizeMachine.Lab)
  | s2 (l : PairSplit.Lab)
  | it (l : ListNatPair.Lab) | n2 (l : NormalizeMachine.Lab) | wi (l : ListNatPair.Lab)
  | ck (l : Check.Lab) | yes | no
  deriving DecidableEq

/-- Every label is named by a small sum type. -/
private def tlOf : (PairSplit.Lab ⊕ NormalizeMachine.Lab ⊕ PairSplit.Lab ⊕ ListNatPair.Lab ⊕
    NormalizeMachine.Lab ⊕ ListNatPair.Lab ⊕ Check.Lab ⊕ Bool) → TL
  | .inl l => .s1 l
  | .inr (.inl l) => .n1 l
  | .inr (.inr (.inl l)) => .s2 l
  | .inr (.inr (.inr (.inl l))) => .it l
  | .inr (.inr (.inr (.inr (.inl l)))) => .n2 l
  | .inr (.inr (.inr (.inr (.inr (.inl l))))) => .wi l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))) => .ck l
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))) => if b then .yes else .no

private instance : Fintype TL :=
  Fintype.ofSurjective tlOf fun l => by
    cases l with
    | s1 l => exact ⟨.inl l, rfl⟩
    | n1 l => exact ⟨.inr (.inl l), rfl⟩
    | s2 l => exact ⟨.inr (.inr (.inl l)), rfl⟩
    | it l => exact ⟨.inr (.inr (.inr (.inl l))), rfl⟩
    | n2 l => exact ⟨.inr (.inr (.inr (.inr (.inl l)))), rfl⟩
    | wi l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl l))))), rfl⟩
    | ck l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))), rfl⟩
    | yes => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr true)))))), rfl⟩
    | no => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr false)))))), rfl⟩

/-! ### Label maps and the program -/

/-- The labels of the first split, which goes on to the first normalization. -/
private def s1L : PairSplit.Lab → TL | .good => .n1 (.read none) | .bad => .no | l => .s1 l
/-- The labels of the first normalization, which goes on to the second split. -/
private def n1L : NormalizeMachine.Lab → TL | .done => .s2 .read | l => .n1 l
/-- The labels of the second split, which goes on to the edge projection. -/
private def s2L : PairSplit.Lab → TL | .good => .it .loop | .bad => .no | l => .s2 l
/-- The labels of the edge projection, which goes on to the second normalization. -/
private def itL : ListNatPair.Lab → TL | .good => .n2 (.read none) | .bad => .no | l => .it l
/-- The labels of the second normalization, which goes on to the color projection. -/
private def n2L : NormalizeMachine.Lab → TL | .done => .wi .loop | l => .n2 l
/-- The labels of the color projection, which goes on to the check phase. -/
private def wiL : ListNatPair.Lab → TL | .good => .ck .oh | .bad => .no | l => .wi l
/-- The labels of the check phase, whose outcomes are the verifier's. -/
private def ckL : Check.Lab → TL | .yes => .yes | .no => .no | l => .ck l

/-- The verifier program. -/
private def prog : TL → TM2.Stmt (fun _ : TK => Bool) TL Bool
  | .s1 l => mapS s1E s1L (PairSplit.prog l)
  | .n1 l => mapS n1E n1L (NormalizeMachine.prog l)
  | .s2 l => mapS s2E s2L (PairSplit.prog l)
  | .it l => mapS itE itL (ListNatPair.prog l)
  | .n2 l => mapS n2E n2L (NormalizeMachine.prog l)
  | .wi l => mapS wiE wiL (ListNatPair.prog l)
  | .ck l => mapS ckE ckL (Check.prog l)
  | .yes | .no => .halt

private theorem embeds_s1 : Embeds s1E s1L PairSplit.prog prog := by
  intro l; cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_s2 : Embeds s2E s2L PairSplit.prog prog := by
  intro l; cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_n1 : Embeds n1E n1L NormalizeMachine.prog prog := by
  intro l; cases l with
  | read _ | copy => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem embeds_n2 : Embeds n2E n2L NormalizeMachine.prog prog := by
  intro l; cases l with
  | read _ | copy => exact Or.inl rfl
  | done => exact Or.inr rfl

private theorem embeds_it : Embeds itE itL ListNatPair.prog prog := by
  intro l; cases l with
  | loop | block | back | pair _ | emit _ | finish _ => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_wi : Embeds wiE wiL ListNatPair.prog prog := by
  intro l; cases l with
  | loop | block | back | pair _ | emit _ | finish _ => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_ck : Embeds ckE ckL Check.prog prog := by
  intro l; cases l with
  | yes | no => exact Or.inr rfl
  | _ => exact Or.inl rfl

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

/-!
## Runs of the DOMINATING SET verifier machine: the phases
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top
  (TK s1E s2E n1E n2E itE wiE ckE tst)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (wt initRegs checkBound)

local notation "CK" => MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K

private theorem s1_good (p r w : List Bool) (C : CK → List Bool) (v : Bool) :
    ∃ v', RunLe prog ((delimit p ++ r).length + 1)
      ⟨some (.s1 .read), v, tst (delimit p ++ r) w [] [] C⟩
      ⟨some (.n1 (.read none)), v', tst r w p [] C⟩ := by
  obtain ⟨v', T, hr, hf, ha⟩ := PairSplit.run_embedded s1E s1L embeds_s1 (delimit p ++ r) v
    (tst (delimit p ++ r) w [] [] C) (by intro k; cases k <;> simp [s1E, PairSplit.st, tst])
  have hu : undelimit (delimit p ++ r) = some (p, r) := undelimit_delimit p r
  have ha := ha p r hu
  rw [hu] at hr
  have he : T = tst r w p [] C := by
    funext k
    cases k with
    | X => simpa [s1E, PairSplit.st, tst] using ha .input
    | P1 => simpa [s1E, PairSplit.st, tst] using ha .left
    | SC => simpa [s1E, PairSplit.st, tst] using ha .scratch
    | _ => exact hf _ (by intro j; cases j <;> simp [s1E])
  exact ⟨v', he ▸ hr⟩

private theorem s1_bad {x : List Bool} (h : undelimit x = none) (w : List Bool) (C : CK → List Bool)
    (v : Bool) : ∃ v' T, RunLe prog (x.length + 1) ⟨some (.s1 .read), v, tst x w [] [] C⟩
      ⟨some .no, v', T⟩ := by
  obtain ⟨v', T, hr, -, -⟩ := PairSplit.run_embedded s1E s1L embeds_s1 x v
    (tst x w [] [] C) (by intro k; cases k <;> simp [s1E, PairSplit.st, tst])
  rw [h] at hr
  exact ⟨v', T, hr⟩

private theorem s2_good (p r w : List Bool) (C : CK → List Bool) (v : Bool) :
    ∃ v', RunLe prog ((delimit p ++ r).length + 1)
      ⟨some (.s2 .read), v, tst (delimit p ++ r) w [] [] C⟩
      ⟨some (.it .loop), v', tst r w [] p C⟩ := by
  obtain ⟨v', T, hr, hf, ha⟩ := PairSplit.run_embedded s2E s2L embeds_s2 (delimit p ++ r) v
    (tst (delimit p ++ r) w [] [] C) (by intro k; cases k <;> simp [s2E, PairSplit.st, tst])
  have hu : undelimit (delimit p ++ r) = some (p, r) := undelimit_delimit p r
  have ha := ha p r hu
  rw [hu] at hr
  have he : T = tst r w [] p C := by
    funext k
    cases k with
    | X => simpa [s2E, PairSplit.st, tst] using ha .input
    | P2 => simpa [s2E, PairSplit.st, tst] using ha .left
    | SC => simpa [s2E, PairSplit.st, tst] using ha .scratch
    | _ => exact hf _ (by intro j; cases j <;> simp [s2E])
  exact ⟨v', he ▸ hr⟩

private theorem s2_bad {x : List Bool} (h : undelimit x = none) (w : List Bool) (C : CK → List Bool)
    (v : Bool) : ∃ v' T, RunLe prog (x.length + 1) ⟨some (.s2 .read), v, tst x w [] [] C⟩
      ⟨some .no, v', T⟩ := by
  obtain ⟨v', T, hr, -, -⟩ := PairSplit.run_embedded s2E s2L embeds_s2 x v
    (tst x w [] [] C) (by intro k; cases k <;> simp [s2E, PairSplit.st, tst])
  rw [h] at hr
  exact ⟨v', T, hr⟩

private theorem n1_run (p r w : List Bool) (C : CK → List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 3) ⟨some (.n1 (.read none)), v, tst r w p [] C⟩
      ⟨some (.s2 .read), v', tst r w [] [] (update C .N (normalizeNat p ++ C .N))⟩ := by
  obtain ⟨v', hr⟩ := normalizeNat_run_frame p (C .N) v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed n1L embeds_n1 hr (S' := tst r w p [] C)
    (by intro k; cases k <;> simp [n1E, NormalizeMachine.st, tst])
  have he : T = tst r w [] [] (update C .N (normalizeNat p ++ C .N)) := by
    funext k
    cases k with
    | P1 => simpa [n1E, NormalizeMachine.st, tst] using ha .input
    | BF => simpa [n1E, NormalizeMachine.st, tst] using ha .buffer
    | C k =>
      by_cases hk : k = .N
      · subst hk; simpa [n1E, NormalizeMachine.st, tst] using ha .output
      · rw [hf _ (by intro j; cases j <;> simp [n1E, Ne.symm hk])]
        simp [tst, hk]
    | _ => exact hf _ (by intro j; cases j <;> simp [n1E])
  exact ⟨v', he ▸ ht⟩

private theorem n2_run (r w : List Bool) (C : CK → List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * r.length + 3) ⟨some (.n2 (.read none)), v, tst r w [] [] C⟩
      ⟨some (.wi .loop), v', tst [] w [] [] (update C .Kc (normalizeNat r ++ C .Kc))⟩ := by
  obtain ⟨v', hr⟩ := normalizeNat_run_frame r (C .Kc) v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed n2L embeds_n2 hr (S' := tst r w [] [] C)
    (by intro k; cases k <;> simp [n2E, NormalizeMachine.st, tst])
  have he : T = tst [] w [] [] (update C .Kc (normalizeNat r ++ C .Kc)) := by
    funext k
    cases k with
    | X => simpa [n2E, NormalizeMachine.st, tst] using ha .input
    | BF => simpa [n2E, NormalizeMachine.st, tst] using ha .buffer
    | C k =>
      by_cases hk : k = .Kc
      · subst hk; simpa [n2E, NormalizeMachine.st, tst] using ha .output
      · rw [hf _ (by intro j; cases j <;> simp [n2E, Ne.symm hk])]
        simp [tst, hk]
    | _ => exact hf _ (by intro j; cases j <;> simp [n2E])
  exact ⟨v', he ▸ ht⟩

private theorem it_run (p r w : List Bool) (C : CK → List Bool) (hU : C .U = []) (hV : C .V = [])
    (v : Bool) : ∃ v' T, RunLe prog (16 * p.length + 3) ⟨some (.it .loop), v, tst r w [] p C⟩
      ⟨some (itL (if (bitDecode (α := List (ℕ × ℕ)) p).isSome then .good else .bad)), v', T⟩ ∧
      ∀ es : List (ℕ × ℕ), bitDecode p = some es →
        T = tst r w [] [] (update (update C .U (bitEncode (es.map Prod.fst))) .V
          (bitEncode (es.map Prod.snd))) := by
  obtain ⟨v', T, hr, hf, ha⟩ := ListNatPair.run_embedded itE itL embeds_it p v (tst r w [] p C)
    (by
      intro k
      rcases k with _ | b | b | k
      · simp [itE, ListNatPair.st, tst]
      · simp [itE, ListNatPair.st, tst]
      · cases b <;> simp [itE, ListNatPair.st, tst, hU, hV]
      · rcases k with k | _ | _ | _ <;> (try cases k) <;>
          simp [itE, ListNatPair.st, NatPair.st, tst])
  refine ⟨v', T, hr, fun es hes => ?_⟩
  have ha := ha es hes
  funext k
  cases k with
  | P2 => simpa [itE, ListNatPair.st, tst] using ha .input
  | LA b => simpa [itE, ListNatPair.st, tst] using ha (.acc b)
  | NP k =>
    have := ha (.pair k)
    rcases k with k | _ | _ | _ <;> (try cases k) <;>
      simpa [itE, ListNatPair.st, NatPair.st, PairSplit.st, tst] using this
  | C k =>
    by_cases h₁ : k = .U
    · subst h₁; simpa [itE, ListNatPair.st, tst] using ha (.output false)
    · by_cases h₂ : k = .V
      · subst h₂; simpa [itE, ListNatPair.st, tst] using ha (.output true)
      · rw [hf _ (by
          intro j
          rcases j with _ | b | b | j <;> (try cases b) <;> simp [itE, Ne.symm h₁, Ne.symm h₂])]
        simp [tst, h₁, h₂]
  | _ => exact hf _ (by intro j; rcases j with _ | b | b | j <;> (try cases b) <;> simp [itE])

private theorem wi_run (w : List Bool) (C : CK → List Bool) (hA : C .A = []) (hB : C .B = [])
    (v : Bool) : ∃ v' T, RunLe prog (16 * w.length + 3) ⟨some (.wi .loop), v, tst [] w [] [] C⟩
      ⟨some (wiL (if (bitDecode (α := List (ℕ × ℕ)) w).isSome then .good else .bad)), v', T⟩ ∧
      ∀ cs : List (ℕ × ℕ), bitDecode w = some cs →
        T = tst [] [] [] [] (update (update C .A (bitEncode (cs.map Prod.fst))) .B
          (bitEncode (cs.map Prod.snd))) := by
  obtain ⟨v', T, hr, hf, ha⟩ := ListNatPair.run_embedded wiE wiL embeds_wi w v (tst [] w [] [] C)
    (by
      intro k
      rcases k with _ | b | b | k
      · simp [wiE, ListNatPair.st, tst]
      · simp [wiE, ListNatPair.st, tst]
      · cases b <;> simp [wiE, ListNatPair.st, tst, hA, hB]
      · rcases k with k | _ | _ | _ <;> (try cases k) <;>
          simp [wiE, ListNatPair.st, NatPair.st, tst])
  refine ⟨v', T, hr, fun cs hcs => ?_⟩
  have ha := ha cs hcs
  funext k
  cases k with
  | W => simpa [wiE, ListNatPair.st, tst] using ha .input
  | LA b => simpa [wiE, ListNatPair.st, tst] using ha (.acc b)
  | NP k =>
    have := ha (.pair k)
    rcases k with k | _ | _ | _ <;> (try cases k) <;>
      simpa [wiE, ListNatPair.st, NatPair.st, PairSplit.st, tst] using this
  | C k =>
    by_cases h₁ : k = .A
    · subst h₁; simpa [wiE, ListNatPair.st, tst] using ha (.output false)
    · by_cases h₂ : k = .B
      · subst h₂; simpa [wiE, ListNatPair.st, tst] using ha (.output true)
      · rw [hf _ (by
          intro j
          rcases j with _ | b | b | j <;> (try cases b) <;> simp [wiE, Ne.symm h₁, Ne.symm h₂])]
        simp [tst, h₁, h₂]
  | _ => exact hf _ (by intro j; rcases j with _ | b | b | j <;> (try cases b) <;> simp [wiE])

private theorem ck_run (n K : ℕ) (us vs as bs : List ℕ) (hl₁ : us.length = vs.length)
    (hl₂ : as.length = bs.length) (v : Bool) :
    ∃ v' T, RunLe prog (checkBound (wt us vs as bs + (Computability.encodeNat K).length))
      ⟨some (.ck .oh), v, tst [] [] [] [] (initRegs n K us vs as bs).stk⟩
      ⟨some (if checkP n K us vs as bs then .yes else .no), v', T⟩ := by
  obtain ⟨v', S', hr⟩ := Check.check_run n K us vs as bs hl₁ hl₂ v
  obtain ⟨T, ht, -, -⟩ := runLe_embed ckL embeds_ck hr
    (S' := tst [] [] [] [] (initRegs n K us vs as bs).stk) (by intro k; simp [ckE, tst])
  refine ⟨v', T, ?_⟩
  cases h : checkP n K us vs as bs <;> rw [h] at ht <;> exact ht

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

/-!
## DOMINATING SET is in NP

`full_run`: the verifier machine, started on `x` and `w`, reaches `yes` exactly when
`dsCheck x w`, within a polynomial number of steps. The generic verifier host turns it into
polynomial-time computability of `dsCheck` (`isPolyTime_dsCheck`), and the certificate
characterization gives `dominatingSet_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top
  (TK tst decode_pair_none decode_nat checkBound_mono)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check (wt initRegs checkBound)

-- The statement of
-- `MetaMathlibExt.Complexity.NPComplete.MultipleKnapsack.CapsTarget.decode_delimit_append`, whose
-- module this file does not import.
private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

/-- The step bound of the verifier. -/
private noncomputable def bound : Polynomial ℕ :=
  Polynomial.C 40 * Polynomial.X + Polynomial.C 22 +
    (Polynomial.C 5 * Polynomial.X + 2) *
      (Polynomial.C 200 * (Polynomial.C 5 * Polynomial.X + 2) * (Polynomial.C 5 * Polynomial.X + 2))

private theorem eval_bound (n : ℕ) : bound.eval n = 40 * n + 20 + checkBound (5 * n + 1) := by
  simp [bound, checkBound]
  ring

private theorem full_run (x w : List Bool) :
    ∃ v S', RunLe prog (bound.eval (x.length + w.length))
      ⟨some (.s1 .read), false, update (update (fun _ => []) TK.X (x.map id)) TK.W (w.map id)⟩
      ⟨some (if dsCheck x w then .yes else .no), v, S'⟩ := by
  have h0 : update (update (fun _ => ([] : List Bool)) TK.X (x.map id)) TK.W (w.map id) =
      tst x w [] [] (fun _ => []) := by
    funext k; cases k <;> simp [tst]
  rw [h0, eval_bound]
  have hmono : ∀ W, W ≤ 5 * (x.length + w.length) + 1 →
      checkBound W ≤ checkBound (5 * (x.length + w.length) + 1) :=
    fun W h => checkBound_mono h
  have hno : ∀ {B : ℕ} {v : Bool} {T : TK → List Bool}, dsCheck x w = false →
      B ≤ 40 * (x.length + w.length) + 20 →
      RunLe prog B ⟨some (.s1 .read), false, tst x w [] [] (fun _ => [])⟩ ⟨some .no, v, T⟩ →
      ∃ v S', RunLe prog (40 * (x.length + w.length) + 20 +
          checkBound (5 * (x.length + w.length) + 1))
        ⟨some (.s1 .read), false, tst x w [] [] (fun _ => [])⟩
        ⟨some (if dsCheck x w then .yes else .no), v, S'⟩ := by
    intro B v T hg hB hr
    refine ⟨v, T, ?_⟩
    rw [hg]
    exact hr.mono (by omega)
  cases hux : undelimit x with
  | none =>
    obtain ⟨v₁, T, r₁⟩ := s1_bad hux w (fun _ => []) false
    exact hno (by simp [dsCheck, decode_pair_none hux]) (by omega) r₁
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hux
    have hlx : x.length = 2 * p.length + 1 + r.length := by
      rw [hx, List.length_append, length_delimit]
    obtain ⟨v₁, r₁⟩ := s1_good p r w (fun _ => []) false
    rw [← hx] at r₁
    obtain ⟨v₂, r₂⟩ := n1_run p r w (fun _ => []) v₁
    cases hur : undelimit r with
    | none =>
      obtain ⟨v₃, T, r₃⟩ := s2_bad hur w _ v₂
      refine hno (by simp [dsCheck, hx, decode_delimit_append, decode_nat,
        decode_pair_none hur]) ?_ ((r₁.trans r₂).trans r₃)
      omega
    | some pr₂ =>
      obtain ⟨p₂, r₂'⟩ := pr₂
      have hr := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hur
      have hlr : r.length = 2 * p₂.length + 1 + r₂'.length := by
        rw [hr, List.length_append, length_delimit]
      obtain ⟨v₃, r₃⟩ := s2_good p₂ r₂' w _ v₂
      rw [← hr] at r₃
      obtain ⟨v₄, T₄, r₄, h₄⟩ := it_run p₂ r₂' w
        (update (fun _ => ([] : List Bool))
          MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.N
          (normalizeNat p ++ [])) (by simp) (by simp) v₃
      cases hp₂ : bitDecode (α := List (ℕ × ℕ)) p₂ with
      | none =>
        rw [hp₂] at r₄
        refine hno (by simp [dsCheck, hx, hr, decode_delimit_append, decode_nat, hp₂]) ?_
          (((r₁.trans r₂).trans r₃).trans r₄)
        omega
      | some es =>
        rw [hp₂] at r₄
        rw [h₄ es hp₂] at r₄
        obtain ⟨v₅, r₅⟩ := n2_run r₂' w _ v₄
        obtain ⟨v₆, T₆, r₆, h₆⟩ := wi_run w
          (update (update (update (update (fun _ => ([] : List Bool))
            MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.N
            (normalizeNat p ++ []))
            MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.U
            (bitEncode (es.map Prod.fst)))
            MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.V
            (bitEncode (es.map Prod.snd)))
            MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.Kc
            (normalizeNat r₂' ++ update (update (update (fun _ => ([] : List Bool))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.N
              (normalizeNat p ++ []))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.U
              (bitEncode (es.map Prod.fst)))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.V
              (bitEncode (es.map Prod.snd))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.Kc))
          (by simp) (by simp) v₅
        cases hw : bitDecode (α := List (ℕ × ℕ)) w with
        | none =>
          rw [hw] at r₆
          refine hno (by simp [dsCheck, hw]) ?_
            (((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆)
          omega
        | some cs =>
          rw [hw] at r₆
          rw [h₆ cs hw] at r₆
          have hl₁ : (es.map Prod.fst).length = (es.map Prod.snd).length := by simp
          have hl₂ : (cs.map Prod.fst).length = (cs.map Prod.snd).length := by simp
          obtain ⟨v₇, T₇, r₇⟩ := ck_run (Computability.decodeNat p) (Computability.decodeNat r₂')
            (es.map Prod.fst) (es.map Prod.snd) (cs.map Prod.fst) (cs.map Prod.snd) hl₁ hl₂ v₆
          have hC : update (update (update (update (update (update (fun _ => ([] : List Bool))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.N
              (normalizeNat p ++ []))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.U
              (bitEncode (es.map Prod.fst)))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.V
              (bitEncode (es.map Prod.snd)))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.Kc
              (normalizeNat r₂' ++ update (update (update (fun _ => ([] : List Bool))
                MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.N
                (normalizeNat p ++ []))
                MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.U
                (bitEncode (es.map Prod.fst)))
                MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.V
                (bitEncode (es.map Prod.snd))
                MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.Kc))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.A
              (bitEncode (cs.map Prod.fst)))
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.K.B
              (bitEncode (cs.map Prod.snd)) =
              (initRegs (Computability.decodeNat p) (Computability.decodeNat r₂')
                (es.map Prod.fst) (es.map Prod.snd) (cs.map Prod.fst)
                (cs.map Prod.snd)).stk := by
            funext k
            cases k <;> simp [initRegs,
              MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Check.Regs.stk,
              normalizeNat_eq_encode_decode]
          rw [hC] at r₆
          have hg : dsCheck x w = checkP (Computability.decodeNat p)
              (Computability.decodeNat r₂') (es.map Prod.fst) (es.map Prod.snd)
              (cs.map Prod.fst) (cs.map Prod.snd) := by
            rw [checkP_eq_ok]
            simp [dsCheck, hx, hr, decode_delimit_append, decode_nat, hp₂, hw]
          rw [hg]
          refine ⟨v₇, T₇, ((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).trans
            r₇).mono ?_⟩
          have hpe := ListNatPair.projection_length_le hp₂
          have hpw := ListNatPair.projection_length_le hw
          have hK : (Computability.encodeNat (Computability.decodeNat r₂')).length ≤
              r₂'.length + 1 := by
            rw [← normalizeNat_eq_encode_decode]
            exact length_normalizeNat_le r₂'
          have hwt := hmono (wt (es.map Prod.fst) (es.map Prod.snd) (cs.map Prod.fst)
            (cs.map Prod.snd) + (Computability.encodeNat (Computability.decodeNat r₂')).length)
            (by simp only [wt]; omega)
          omega

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification.Top

/-!
## DOMINATING SET is in NP: the host and the theorem
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

/-- The verifier as a host component. -/
private noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top.TK
  Γ := fun _ => Bool
  finΓ := fun _ => inferInstance
  L := Top.TL
  prog := Top.prog
  ks := (Finset.univ :
    Finset MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top.TK).toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := Finset.mem_toList.2 (Finset.mem_univ k)

/-- **The DOMINATING SET certificate verifier is polynomial-time.** The certificate verifier for
DOMINATING SET is the function that sends a pair $(x, w)$ of bit strings, an encoded instance and an
encoded certificate, to true or false. It accepts $(x, w)$ exactly when the canonical bitstring
decoder reads from $x$ an instance $(n, E, K)$, a triple of a natural number $n$, a finite list $E$
of pairs of natural numbers and a natural number $K$, reads from $w$ a finite list $C$ of pairs of
natural numbers, and $C$ passes the certificate check for $(n, E, K)$. The certificate check for
$(n, E, K)$ asks of a finite list $C$ of pairs of natural numbers that $C$ give each edge $(u, v)$
of $E$, in order, one pair $(a, b)$, read as the colors of $u$ and of $v$; that every edge have
$u < n$, $v < n$ and $u \ne v$, with $b = v$ whenever $a = v$ and $a = u$ whenever $b = u$; that no
two edges be equal or reversed, and that equal endpoints get equal colors; and that $n \le K + T$,
where $T$ is the number of edges with $a = v$ or $b = u$.

This function is polynomial-time computable with respect to the canonical bitstring encodings: there
are a multi-stack Turing machine with finitely many stacks, function labels and internal states and
a finite input stack alphabet, identifications of its input and output stack alphabets with the
booleans, and a polynomial $p$ with natural-number coefficients, such that for every pair $(x, w)$
the machine, started at its main function in its initial state with the encoding of $(x, w)$ on its
input stack and every other stack empty, halts within $p(N)$ steps, where $N$ is the length of that
encoding, with the encoding of the verifier's answer on its output stack, every other stack empty
and its internal state equal to its initial state.

Source: derived here. -/
theorem isPolyTime_dsCheck :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fun q : List Bool × List Bool =>
      dsCheck q.1 q.2 :=
  Cslib.Complexity.Host.isPolyTime_verifier (c := comp)
    (cX := MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top.TK.X)
    (cW := MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top.TK.W)
    (gX := id) (gW := id) (start := Top.TL.s1 .read) (yes := Top.TL.yes) (no := Top.TL.no)
    dsCheck Top.bound
    (by decide) (by decide) rfl rfl Top.full_run

end MetaMathlibExt.Complexity.NPComplete.DominatingSet.Verification

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- **DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem dominatingSet_mem_NP :
    dominatingSetDec ∈ Cslib.Complexity.NP :=
  Verification.dominatingSetDec_mem_NP_of_isPolyTime Verification.isPolyTime_dsCheck

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
