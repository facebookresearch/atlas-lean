/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Operator-by-operator (sum-check style) protocols

A generic `k`-round interactive protocol in the style of the sum-check protocol of Lund, Fortnow,
Karloff and Nisan and of Shamir's protocol for TQBF, over a commutative ring `F` (in applications a
finite field). The prover sends one univariate polynomial per round; the verifier checks it against
the current claim through a round-dependent operator, draws a challenge and continues with the
polynomial's value at the challenge as the new claim.

## Conventions

* The state of the protocol is the list `rs : List F` of challenges drawn so far, oldest first.
  Round `i` is played in a state with `rs.length = i`. Any other per-round data (the current
  point, the variable a linearization acts on, its current value) must be a function of `rs` and
  of data fixed in advance; the operators and the truth function below receive `rs`.
* `d : ℕ` is the degree bound and `Op : ℕ → List F → F[X] → F` the consistency operator: in round
  `i` at state `rs` a polynomial `g` is consistent with the claim `c` iff `c = Op i rs g`.
  Shamir's operators fit: `∀_v` is `Op g = g.eval 1 * g.eval 0`, `∃_v` is
  `Op g = 1 - (1 - g.eval 1) * (1 - g.eval 0)`, linearization in a variable whose current value
  is `x` (read from `rs`) is `Op g = x * g.eval 1 + (1 - x) * g.eval 0`, and the sum-check
  operator is `Op g = g.eval 0 + g.eval 1`.
* `T : ℕ → List F → F` is the truth function: `T i rs` is the true value of the claim in round `i`
  at state `rs`; the verifier evaluates `T k rs` itself at the end.
* `H : ℕ → List F → F[X]` gives the honest polynomials. `IsHonest k d Op T H` says that for
  `i < k` and `rs.length = i`: `(H i rs).natDegree ≤ d`, `T i rs = Op i rs (H i rs)` and
  `T (i + 1) (rs ++ [r]) = (H i rs).eval r` for every `r`.
* A prover is any function `P : List F → F[X]`; `verify d Op T P rs c rest` runs the verifier from
  state `rs` with claim `c` on the remaining challenges `rest`, and `accepts d Op T c₀ P r` runs it
  from the empty state with claim `c₀` on the challenge vector `r : Fin k → F`.

## Main results

* `card_filter_eval_eq_le`: two distinct polynomials of degree at most `d` over a domain agree on
  at most `d` points.
* `accepts_honest`: completeness, the honest prover from the true claim is always accepted.
* `card_accepts_le`: soundness, from a false claim every prover is accepted on at most
  `k * d * |F| ^ (k - 1)` challenge vectors; `card_accepts_mul_le` is the same bound in the form
  `#accepting * |F| ≤ k * d * |F| ^ k`, that is acceptance probability at most `k * d / |F|`.

## References

* C. Lund, L. Fortnow, H. Karloff and N. Nisan, "Algebraic methods for interactive proof
  systems", J. ACM 39 (1992) 859-868.
* A. Shamir, "IP = PSPACE", J. ACM 39 (1992) 869-877.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Sections 8.3-8.4.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.SumCheck

section RootBound

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]

/-- **Root bound.** If $g \ne h$ are polynomials over a domain $F$ with
$\deg g \le d$ and $\deg h \le d$, then $\#\{r \in F \mid g(r) = h(r)\} \le d$. -/
theorem card_filter_eval_eq_le {d : ℕ} {g h : F[X]} (hgh : g ≠ h) (hg : g.natDegree ≤ d)
    (hh : h.natDegree ≤ d) :
    (Finset.univ.filter fun r => g.eval r = h.eval r).card ≤ d := by
  have hne : g - h ≠ 0 := sub_ne_zero.mpr hgh
  calc (Finset.univ.filter fun r => g.eval r = h.eval r).card
      ≤ (g - h).roots.toFinset.card := by
        apply Finset.card_le_card
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, hr.2, sub_self]
    _ ≤ Multiset.card (g - h).roots := Multiset.toFinset_card_le _
    _ ≤ (g - h).natDegree := card_roots' _
    _ ≤ d := (natDegree_sub_le g h).trans (max_le hg hh)

end RootBound

section Protocol

variable {F : Type*} [Semiring F]

/-- **Honest prover.** For honest polynomials $H$, the prover that answers $H_i(rs)$ in the
round $i = |rs|$: $P(rs) = H_{|rs|}(rs)$. -/
noncomputable def honestProver (H : ℕ → List F → F[X]) : List F → F[X] :=
  fun rs => H rs.length rs

/-- **Honest polynomials.** `IsHonest k d Op T H` holds iff for every round $i < k$ and every
state $rs$ with $|rs| = i$:
$\deg H_i(rs) \le d$, $T_i(rs) = \mathrm{Op}_i(rs, H_i(rs))$ and
$T_{i+1}(rs \mathbin{+\!\!+} [r]) = H_i(rs)(r)$ for all $r \in F$. -/
structure IsHonest (k d : ℕ) (Op : ℕ → List F → F[X] → F) (T : ℕ → List F → F)
    (H : ℕ → List F → F[X]) : Prop where
  /-- The honest polynomial of round `i` has degree at most `d`. -/
  natDegree_le : ∀ i < k, ∀ rs : List F, rs.length = i → (H i rs).natDegree ≤ d
  /-- The true claim of round `i` is the operator applied to the honest polynomial. -/
  op_eq : ∀ i < k, ∀ rs : List F, rs.length = i → T i rs = Op i rs (H i rs)
  /-- The true claim of round `i + 1` is the honest polynomial of round `i` at the challenge. -/
  eval_eq : ∀ i < k, ∀ (rs : List F) (r : F), rs.length = i →
    T (i + 1) (rs ++ [r]) = (H i rs).eval r

variable [DecidableEq F]

/-- **Verifier run.** The verifier with degree bound $d$, operators $\mathrm{Op}$ and final
check $T$, facing prover $P$, from state $rs$ with claim $c$ on the remaining challenges:
on $[]$ it accepts iff $c = T_{|rs|}(rs)$; on $r :: rest$, with $g = P(rs)$, it accepts iff
$\deg g \le d$, $c = \mathrm{Op}_{|rs|}(rs, g)$ and it accepts from state $rs \mathbin{+\!\!+} [r]$
with claim $g(r)$ on $rest$. -/
noncomputable def verify (d : ℕ) (Op : ℕ → List F → F[X] → F) (T : ℕ → List F → F)
    (P : List F → F[X]) : List F → F → List F → Bool
  | rs, c, [] => decide (c = T rs.length rs)
  | rs, c, r :: rest =>
      (decide ((P rs).natDegree ≤ d) && decide (c = Op rs.length rs (P rs))) &&
        verify d Op T P (rs ++ [r]) ((P rs).eval r) rest

/-- **Acceptance.** The verifier accepts prover $P$ from the initial claim $c_0$ on the
challenge vector $r : \mathrm{Fin}\ k \to F$ iff
`verify d Op T P [] c₀ [r 0, …, r (k - 1)] = true`. -/
noncomputable def accepts (d : ℕ) (Op : ℕ → List F → F[X] → F) (T : ℕ → List F → F) (c₀ : F)
    (P : List F → F[X]) {k : ℕ} (r : Fin k → F) : Bool :=
  verify d Op T P [] c₀ (List.ofFn r)

variable {d k : ℕ} {Op : ℕ → List F → F[X] → F} {T : ℕ → List F → F} {H : ℕ → List F → F[X]}
  {P : List F → F[X]}

@[simp]
theorem verify_nil (rs : List F) (c : F) :
    verify d Op T P rs c [] = decide (c = T rs.length rs) := rfl

@[simp]
theorem verify_cons (rs : List F) (c r : F) (rest : List F) :
    verify d Op T P rs c (r :: rest) =
      ((decide ((P rs).natDegree ≤ d) && decide (c = Op rs.length rs (P rs))) &&
        verify d Op T P (rs ++ [r]) ((P rs).eval r) rest) := rfl

/-- Completeness from an arbitrary state: from a state $rs$ with $|rs| + |rest| = k$ and the
true claim $T_{|rs|}(rs)$, the honest prover is accepted on every list of remaining
challenges $rest$. -/
theorem verify_honest (hH : IsHonest k d Op T H) (rest rs : List F)
    (hk : rs.length + rest.length = k) :
    verify d Op T (honestProver H) rs (T rs.length rs) rest = true := by
  induction rest generalizing rs with
  | nil => simp
  | cons r rest ih =>
    have hlt : rs.length < k := by
      simp only [List.length_cons] at hk
      omega
    have h1 := hH.natDegree_le rs.length hlt rs rfl
    have h2 := hH.op_eq rs.length hlt rs rfl
    have h3 := hH.eval_eq rs.length hlt rs r rfl
    have hlen : (rs ++ [r]).length = rs.length + 1 := by simp
    have ih' := ih (rs ++ [r]) (by simp only [List.length_cons] at hk; omega)
    rw [hlen, h3] at ih'
    rw [verify_cons, show honestProver H rs = H rs.length rs from rfl, ← h2, ih']
    simp [h1]

/-- **Completeness.** If `IsHonest k d Op T H`, the honest prover $P(rs) = H_{|rs|}(rs)$
starting from the true claim $c_0 = T_0([])$ is accepted on every challenge vector
$r : \mathrm{Fin}\ k \to F$. -/
theorem accepts_honest (hH : IsHonest k d Op T H) (r : Fin k → F) :
    accepts d Op T (T 0 []) (honestProver H) r = true :=
  verify_honest hH (List.ofFn r) [] (by simp)

end Protocol

section Soundness

variable {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]
  {d k : ℕ} {Op : ℕ → List F → F[X] → F} {T : ℕ → List F → F} {H : ℕ → List F → F[X]}

omit [IsDomain F] in
/-- Counting the remaining challenge vectors of length `m + 1` by their first entry. -/
private theorem card_filter_verify_succ (P : List F → F[X]) (rs : List F) (c : F) (m : ℕ) :
    (Finset.univ.filter fun f : Fin (m + 1) → F => verify d Op T P rs c (List.ofFn f) = true).card
      = ∑ r : F, (Finset.univ.filter fun rest : Fin m → F =>
          verify d Op T P rs c (r :: List.ofFn rest) = true).card := by
  calc _ = ∑ f : Fin (m + 1) → F,
        if verify d Op T P rs c (List.ofFn f) = true then 1 else 0 := Finset.card_filter _ _
    _ = ∑ x : F × (Fin m → F), if verify d Op T P rs c
          (List.ofFn (Fin.cons x.1 x.2 : Fin (m + 1) → F)) = true then 1 else 0 :=
        (Fintype.sum_equiv (Fin.consEquiv fun _ => F) _ _ fun _ => rfl).symm
    _ = ∑ r : F, ∑ rest : Fin m → F, if verify d Op T P rs c
          (List.ofFn (Fin.cons r rest : Fin (m + 1) → F)) = true then 1 else 0 :=
        Fintype.sum_prod_type _
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun rest _ => ?_
        simp [List.ofFn_succ]

/-- Soundness from an arbitrary state: from a state $rs$ with $|rs| + m = k$ and a false claim
$c \ne T_{|rs|}(rs)$, every prover $P$ is accepted on at most $m \cdot d \cdot |F|^{m-1}$ of the
vectors of remaining challenges $Fin\ m \to F$. -/
theorem card_verify_le (hH : IsHonest k d Op T H) (P : List F → F[X]) (m : ℕ) (rs : List F)
    (c : F) (hk : rs.length + m = k) (hc : c ≠ T rs.length rs) :
    (Finset.univ.filter fun rest : Fin m → F =>
        verify d Op T P rs c (List.ofFn rest) = true).card ≤
      m * d * Fintype.card F ^ (m - 1) := by
  induction m generalizing rs c with
  | zero => simp [hc]
  | succ m ih =>
    have hlt : rs.length < k := by omega
    rw [card_filter_verify_succ]
    by_cases hcond : (P rs).natDegree ≤ d ∧ c = Op rs.length rs (P rs)
    · obtain ⟨hdeg, hc'⟩ := hcond
      have hne : P rs ≠ H rs.length rs := by
        intro he
        apply hc
        rw [hc', he, hH.op_eq rs.length hlt rs rfl]
      have hstep : ∀ (r : F) (L : List F),
          verify d Op T P rs c (r :: L) = verify d Op T P (rs ++ [r]) ((P rs).eval r) L := by
        intro r L
        simp [hdeg, hc']
      simp only [hstep]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r => (P rs).eval r = (H rs.length rs).eval r)]
      have hB := card_filter_eval_eq_le hne hdeg (hH.natDegree_le rs.length hlt rs rfl)
      have h1 := Finset.sum_le_card_nsmul
        (Finset.univ.filter fun r => (P rs).eval r = (H rs.length rs).eval r)
        (fun r => (Finset.univ.filter fun rest : Fin m → F =>
          verify d Op T P (rs ++ [r]) ((P rs).eval r) (List.ofFn rest) = true).card)
        (Fintype.card F ^ m) (fun r _ => (Finset.card_filter_le _ _).trans (by simp))
      have h2 := Finset.sum_le_card_nsmul
        (Finset.univ.filter fun r => ¬(P rs).eval r = (H rs.length rs).eval r)
        (fun r => (Finset.univ.filter fun rest : Fin m → F =>
          verify d Op T P (rs ++ [r]) ((P rs).eval r) (List.ofFn rest) = true).card)
        (m * d * Fintype.card F ^ (m - 1)) (fun r hr => by
          rw [Finset.mem_filter] at hr
          refine ih (rs ++ [r]) ((P rs).eval r) (by simp; omega) ?_
          rw [List.length_append, List.length_singleton, hH.eval_eq rs.length hlt rs r rfl]
          exact hr.2)
      have hC := Finset.card_le_univ
        (Finset.univ.filter fun r => ¬(P rs).eval r = (H rs.length rs).eval r)
      have hqX : Fintype.card F * (m * d * Fintype.card F ^ (m - 1)) =
          m * d * Fintype.card F ^ m := by
        cases m with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      rw [smul_eq_mul] at h1 h2
      calc _ ≤ _ := add_le_add h1 h2
        _ ≤ d * Fintype.card F ^ m + Fintype.card F * (m * d * Fintype.card F ^ (m - 1)) :=
          add_le_add (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_right _ hC)
        _ = (m + 1) * d * Fintype.card F ^ (m + 1 - 1) := by
          rw [hqX, Nat.add_sub_cancel]
          ring
    · have hfalse : ∀ (r : F) (L : List F), verify d Op T P rs c (r :: L) = false := by
        intro r L
        rw [verify_cons]
        by_cases h1 : (P rs).natDegree ≤ d
        · have h2 : ¬c = Op rs.length rs (P rs) := fun h2 => hcond ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hfalse]
      simp

/-- **Soundness.** If `IsHonest k d Op T H` and the initial claim is false, $c_0 \ne T_0([])$,
then for every prover $P$:
$\#\{r : \mathrm{Fin}\ k \to F \mid \text{the verifier accepts}\} \le k \cdot d \cdot |F|^{k-1}$. -/
theorem card_accepts_le (hH : IsHonest k d Op T H) (P : List F → F[X]) {c₀ : F}
    (hc₀ : c₀ ≠ T 0 []) :
    (Finset.univ.filter fun r : Fin k → F => accepts d Op T c₀ P r = true).card ≤
      k * d * Fintype.card F ^ (k - 1) :=
  card_verify_le hH P k [] c₀ (by simp) hc₀

/-- **Soundness, probability form.** If `IsHonest k d Op T H` and $c_0 \ne T_0([])$, then for
every prover $P$:
$\#\{r : \mathrm{Fin}\ k \to F \mid \text{the verifier accepts}\} \cdot |F| \le
k \cdot d \cdot |F|^k$, that is the acceptance probability over uniform challenges is at most
$k d / |F|$. -/
theorem card_accepts_mul_le (hH : IsHonest k d Op T H) (P : List F → F[X]) {c₀ : F}
    (hc₀ : c₀ ≠ T 0 []) :
    (Finset.univ.filter fun r : Fin k → F => accepts d Op T c₀ P r = true).card *
        Fintype.card F ≤ k * d * Fintype.card F ^ k := by
  calc _ ≤ k * d * Fintype.card F ^ (k - 1) * Fintype.card F :=
        Nat.mul_le_mul_right _ (card_accepts_le hH P hc₀)
    _ = k * d * Fintype.card F ^ k := by
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring

end Soundness

end Cslib.Complexity.SumCheck
