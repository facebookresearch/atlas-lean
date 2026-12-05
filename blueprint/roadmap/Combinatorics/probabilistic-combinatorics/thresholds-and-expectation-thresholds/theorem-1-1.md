# Thresholds versus fractional expectation-thresholds

There is a real constant $C$ such that for every finite set $X$ and every increasing family
$\mathcal F\subseteq 2^X$ with largest minimal member of size $\ell(\mathcal F)\ge 2$,

$$
p_c(\mathcal F)\le C\,q_f(\mathcal F)\ln\ell(\mathcal F).
$$

Here $p_c$ is the half-probability threshold, $q_f$ is the fractional expectation-threshold,
and the logarithm is natural. The same $C$ works independently of both $X$ and $\mathcal F$.
The rank restriction matters for the untruncated size: at rank one the logarithm is zero,
whereas a nontrivial increasing family has positive threshold. The source theorem does not
specify $C$; see the [conditional reduction](threshold-le-of-integral-bound.md) for a
different statement with a [numerical coefficient](k.md).

## Sources

- Keith Frankston, Jeff Kahn, Bhargav Narayanan and Jinyoung Park, [*Thresholds versus fractional expectation-thresholds*](https://doi.org/10.4007/annals.2021.194.2.2), Ann. of Math. 194(2) (2021), [arXiv version](https://arxiv.org/abs/1910.13433v2), Theorem 1.1.
- Finite-family formulation adapted from [AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge) (v1.0.0, `e32eb14`) via `leanprover/lean-eval` (`38361be`, problem `annals_fractional_expectation_thresholds`); the constant is quantified explicitly here.
