/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EpsilonNets

/-!
# ε-samples compose

An $\varepsilon$-sample of a finite set of points of a range space that has no repeated points is
the ground set of a projected range space, whose ranges are the traces of the ranges on it. An
$\varepsilon'$-sample of that projected space is an $(\varepsilon + \varepsilon')$-sample of the
original set whenever $\varepsilon + \varepsilon' \le 1$.

## Main results

* `Hypergraph.IsEpsilonSample.trans`: an $\varepsilon'$-sample of the projection of a range space
  onto an $\varepsilon$-sample given as a finite set is an $(\varepsilon + \varepsilon')$-sample,
  for $\varepsilon + \varepsilon' \le 1$.

## Implementation notes

* The first sample is a `Finset`, so that it is the ground set of the projected range space
  `Hypergraph.restrict`, and its fractions, which `Hypergraph.IsEpsilonSample` counts on its
  multiset, are the uniform masses `Hypergraph.rangeMass` on it. The second sample is any
  multiset.
* The fraction of each range in the first sample lies within $\varepsilon$ of its fraction in the
  original set and within $\varepsilon'$ of its fraction in the second sample, and the triangle
  inequality gives the bound.

## References

* S. Har-Peled, *Geometric Approximation Algorithms*, Mathematical Surveys and Monographs 173,
  American Mathematical Society (2011) (not read); the revised online Chapter 7, *On Complexity,
  Sampling, ε-Nets and ε-Samples*, as posted by the author (the version read): Definition 7.3.1
  (p. 101) and Claim 7.3.9 with its proof (pp. 107–108).
-/

public section

namespace Hypergraph

variable {α : Type*}

-- The uniform mass of a range on a finite set is that of its trace on the set.
private theorem rangeMass_inter_self (C : Finset α) (r : Set α) :
    rangeMass C (r ∩ C) = rangeMass C r := by
  simp only [rangeMass, Set.inter_assoc, Set.inter_self]

-- The fraction of a range among the points of a finite set, counted as a multiset, is its
-- uniform mass on the set.
private theorem card_filter_val_div (C : Finset α) (r : Set α) [DecidablePred (· ∈ r)] :
    ((C.val.filter (· ∈ r)).card : ℝ) / C.val.card = rangeMass C r := by
  rw [rangeMass_eq_card_filter]
  rfl

/-- **ε-samples compose.** Let $(X, \mathcal R)$ be a range space, let $x \subseteq X$ be a finite
nonempty set, and for a finite nonempty multiset $Z$ of points and a range $r$ let $m_Z(r)$ be
the fraction of the points of $Z$, counted with multiplicity, that lie in $r$. Let
$C \subseteq x$ be an $\varepsilon$-sample for $x$ with no repeated points:
$|m_x(r) - m_C(r)| \le \varepsilon$ for every range $r$. Let $C'$ be an $\varepsilon'$-sample
for $C$ of the projected range space $(X \cap C, \{r \cap C : r \in \mathcal R\})$, with
$\varepsilon + \varepsilon' \le 1$. Then $C'$ is an $(\varepsilon + \varepsilon')$-sample for $x$
of $(X, \mathcal R)$: $|m_x(r) - m_{C'}(r)| \le \varepsilon + \varepsilon'$ for every range $r$.
Here $0 \le \varepsilon, \varepsilon' \le 1$, each sample is a nonempty multiset of points of the
set it samples, and $C'$ may have repeated points. For a finite range space and $x = X$, these
are the $\varepsilon$-samples of the range space itself.

Source: derived here, for Claim 7.3.9 of S. Har-Peled, *Geometric Approximation Algorithms*,
Mathematical Surveys and Monographs 173, American Mathematical Society (2011) (not read);
numbering of the revised online Chapter 7, *On Complexity, Sampling, ε-Nets and ε-Samples*, as
posted by the author (the version read): Claim 7.3.9 (p. 107), which is stated there for a finite
range space and samples of its whole ground set, with $\varepsilon$-samples as in Definition
7.3.1 (p. 101). -/
theorem IsEpsilonSample.trans {S : Hypergraph α} {x C : Finset α} {C' : Multiset α}
    {ε ε' : ℝ} (hC : S.IsEpsilonSample x ε C.val)
    (hC' : (S.restrict (C : Set α)).IsEpsilonSample C ε' C') (hεε' : ε + ε' ≤ 1) :
    S.IsEpsilonSample x (ε + ε') C' := by
  classical
  obtain ⟨hx, hxS, ⟨hε, -⟩, -, hCx, hCr⟩ := hC
  obtain ⟨-, -, ⟨hε', -⟩, hC'0, hC'C, hC'r⟩ := hC'
  refine ⟨hx, hxS, ⟨add_nonneg hε hε', hεε'⟩, hC'0, fun a ha => hCx a (hC'C a ha),
    fun r hr => ?_⟩
  have h₁ := hCr r hr
  have h₂ := hC'r (r ∩ C) ⟨r, hr, rfl⟩
  have hf : @Multiset.filter α (· ∈ r ∩ (C : Set α)) (fun _ => Classical.propDecidable _) C' =
      @Multiset.filter α (· ∈ r) (fun _ => Classical.propDecidable _) C' :=
    @Multiset.filter_congr α _ _ (fun _ => Classical.propDecidable _)
      (fun _ => Classical.propDecidable _) C' fun a ha =>
        ⟨And.left, fun h => ⟨h, Finset.mem_coe.2 (hC'C a ha)⟩⟩
  rw [card_filter_val_div] at h₁
  rw [rangeMass_inter_self, hf] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end Hypergraph
