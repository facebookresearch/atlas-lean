# Sieves classify subpresheaves

For a category $C$ with object and arrow universes $u,v$, the category of presheaves valued in sets of universe $\max(u,v)$ has a classifier whose value at an object $X$ is the set of sieves on $X$ (families of arrows into $X$ closed under precomposition). The truth map from the terminal presheaf selects the maximal sieve. For a monomorphism $m:F\to G$, the characteristic map sends $x$ in $G(X)$ to the sieve of arrows $a:Y\to X$ for which the restriction of $x$ along $a$ lies in the image of the component $m_Y:F(Y)\to G(Y)$. Pulling truth back along this map classifies $m$.

## Idea

A section may fail to belong to a subpresheaf over $X$ but belong after restriction. The sieve records every restriction where it does belong.

## Statements

- [Sieves classify subpresheaves: definition](statement.md) (`CategoryTheory.Presheaf.classifier`)
