# Sieves classify subpresheaves: definition

For a category $C$ with object and arrow universes $u,v$, the category of presheaves valued in sets of universe $\max(u,v)$ has a classifier whose value at an object $X$ is the set of sieves on $X$ (families of arrows into $X$ closed under precomposition). The truth map from the terminal presheaf selects the maximal sieve. For a monomorphism $m:F\to G$, the characteristic map sends $x$ in $G(X)$ to the sieve of arrows $a:Y\to X$ for which the restriction of $x$ along $a$ lies in the image of the component $m_Y:F(Y)\to G(Y)$. Pulling truth back along this map classifies $m$.

Source: Mathlib, [`CategoryTheory.Presheaf.classifier`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Topos/Sheaf.lean#L116 "CategoryTheory.Presheaf.classifier").
