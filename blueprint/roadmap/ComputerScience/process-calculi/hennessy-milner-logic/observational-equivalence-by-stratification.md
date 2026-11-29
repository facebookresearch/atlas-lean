# Observational equivalence by stratification

Let $P$ be a set of processes and $(R_i)_{i \in I}$ a family of binary relations on $P$, the observation relations; $(p, p') \in R_i$ is an $i$-experiment on $p$. Define relations $\sim_n$ on $P$ by $\sim_0 = P \times P$ and $p \sim_{n+1} q$ if for every $i \in I$:

1. $(p, p') \in R_i$ implies $(q, q') \in R_i$ and $p' \sim_n q'$ for some $q'$;
2. $(q, q') \in R_i$ implies $(p, p') \in R_i$ and $p' \sim_n q'$ for some $p'$.

Processes $p$ and $q$ are *observationally equivalent*, $p \sim q$, if $p \sim_n q$ for every $n$. Equivalently $\sim = \bigcap_n E^n(P \times P)$, where for $S \subseteq P \times P$ the relation $E(S)$ holds of $(p, q)$ when the two clauses above hold with $S$ in place of $\sim_n$. A relation $R_i$ is *image-finite* if $\{ p' \mid (p, p') \in R_i \}$ is finite for every $p$.

For the labelled transition system $L$ with `L.Tr p i p'` exactly when $(p,p') \in R_i$, CSLib's `bisimulationStep L L` is $E$ and `HomBisimilarityApprox L n` at each natural number $n$ is $E^n(P \times P)$. The theorem `BisimilarityApprox.omega_iff`, applied with $L$ on both sides, says that `HomBisimilarityApprox L` at $\omega$ is membership at every natural-number depth. This identifies the $\omega$ stratum with $\sim$ without assuming image-finiteness. In this representation, `L.ImageFinite` means that every $R_i$ is image-finite.

## Sources

- Matthew Hennessy and Robin Milner, "Algebraic Laws for Nondeterminism and Concurrency", *Journal of the ACM* 32(1):137–161, 1985, <https://www.scss.tcd.ie/matthew.hennessy/pubs/old/HMjacm85.pdf>, §2.1, p. 139: the relations $\sim_n$, the map $E$ and the definition of image-finiteness.
- The CSLib contributors, *cslib* at revision `22b39634`: [`bisimulationStep`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Bisimulation.lean#L298-L306), [`BisimilarityApprox.natCast_eq_iterate` and `BisimilarityApprox.omega_iff`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Bisimulation.lean#L436-L447), and [`LTS.ImageFinite`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/LTS/Basic.lean#L326-L327).
