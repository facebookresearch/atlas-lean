# Statement holds

Claimed to hold (unrefereed): Target: all n, 0<=p<1, origin-symmetric convex bodies, 0<=t<=1: |Wulff body of
L_p data| >= |K|^(1-t)|C|^t (p=0 is the log combination). Lean proves the p=0 case for n>=1 with
the identical Wulff/log-combination definition; for 0<p<1 the power mean of support values
dominates the geometric mean, so the L_p body contains the log body (monotone implication
recorded by Boroczky-Lutwak-Yang-Zhang); n=0 is trivial. Target is source-faithful; Lean proves
the p=0 case with identical definitions, and for 0<p<1 the weighted power mean of positive
support values dominates the geometric mean, so the L_p Wulff body contains the log body (n=0
trivial). The existing target is claimed to hold. This records only the registered targets as externally
resolved. Retained companion definitions are not promoted to proved or wanted assertions; no
external proof was replayed or imported by this migration. Source: OpenAI, The logarithmic
Brunn-Minkowski conjecture (preprint, Sep 23 2026; family 091),
https://raw.githubusercontent.com/openai/math/main/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling, independent third party), independent replay
of lean/ComparatorChallenges/LogBrunnMinkowski.json / LogBrunnMinkowski.lean,
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Joseph M. Reilly (Northeastern University), independent replay of LogBrunnMinkowski (in
formalization.yaml); J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus
(Zenodo, Oct 2026), https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct
2026), https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/LPBrunnMinkowskiConjecture`.
