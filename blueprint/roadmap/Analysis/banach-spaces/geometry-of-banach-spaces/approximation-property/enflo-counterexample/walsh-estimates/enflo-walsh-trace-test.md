# A finite Walsh trace test

Give the real span of $W_{n-1}\cup W_{n+1}$ the supremum norm and use the Walsh basis $W_{n-1}\cup W_{n+1}$. For every linear endomorphism $T$ of that span, some translation/permutation isometry $U$ satisfies $|\operatorname{tr}_{W_{n-1}}(T)-\operatorname{tr}_{W_{n+1}}(T)|\le(2/n)\|TUf_n\|/\|Uf_n\|$, where $f_n$ is the difference of the two level kernels each divided by its own supremum norm.

## Proof sketch

Average $U^{-1}TU$ over the finite isometry group. Translation invariance makes the average diagonal in characters and permutation invariance makes it scalar on each level. Evaluation of its action on f_n at0 gives the trace difference. One orbit test realizes at least the average norm, and ||f_n||=2/n.

## Depends on

- [Enflo's normalized diagonal trace](../../tensor-trace-obstructions/enflo-normalized-diagonal-trace.md)
- [Walsh levels for Enflo’s construction](enflo-walsh-levels.md)
- [The adjacent Walsh-level kernel bound](walsh-level-kernel-bound.md)

## Sources

- P. Enflo, [A counterexample to the approximation problem in Banach spaces](https://doi.org/10.1007/BF02392270), *Acta Mathematica* 130 (1973), 309–317, Lemma 5 and its averaging argument, p. 313.
