# The chromatic convergence theorem

For every finite $p$-local spectrum $X$, Ravenel's chromatic convergence theorem identifies $X$ with the homotopy inverse limit of the $E(n)$-local tower:

$$X\xrightarrow{\simeq}\operatorname{holim}_n L_nX.$$

In particular the theorem recovers the **$p$-local** sphere from these stages, not its $p$-completion. Its inverse limit is a limit of spectra: the associated homotopy-group sequence has a derived-limit term,

$$0\longrightarrow\lim{}^1_n\pi_{q+1}L_nX\longrightarrow\pi_q X\longrightarrow\lim_n\pi_q L_nX\longrightarrow0.$$

The result as stated requires finiteness. It does not assert that localization at all finite heights detects an arbitrary $p$-local spectrum or that any single height suffices. This is the step that justifies using the tower to recover finite spectra, after the localized stages and their transition maps have been understood.

## Depends on

- [Chromatic localization](chromatic-localization.md)
- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)

## Sources

- Douglas C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics Studies 128, Princeton University Press, 1992, the chromatic convergence theorem.
- Jacob Lurie, [*The Chromatic Convergence Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture32.pdf), Lecture 32.
