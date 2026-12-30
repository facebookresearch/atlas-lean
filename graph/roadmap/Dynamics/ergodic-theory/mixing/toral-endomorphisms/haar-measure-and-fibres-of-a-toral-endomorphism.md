# Haar measure and fibres of a toral endomorphism

Let $N\ge1$, let $\mathbb T^N=\mathbb R^N/\mathbb Z^N$ with its [Haar probability measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $\lambda$, and let $M$ be an $N\times N$ integer matrix with $\det M\ne0$. Write $f_M:\mathbb T^N\to\mathbb T^N$ for the map $f_M(x+\mathbb Z^N)=Mx+\mathbb Z^N$, well defined because $M\mathbb Z^N\subseteq\mathbb Z^N$. Then

1. $f_M$ is surjective;
2. $f_M$ preserves $\lambda$, that is, $(f_M)_*\lambda=\lambda$;
3. every point of $\mathbb T^N$ has exactly $|\det M|$ preimages under $f_M$.

## Depends on

- [The torus](../../lax-approximation-theorem/torus.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Uniqueness of regular invariant measures up to scale](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Integration against a pushforward law](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.2, Lemma 6.2 and its proof, pp. 45–46.
