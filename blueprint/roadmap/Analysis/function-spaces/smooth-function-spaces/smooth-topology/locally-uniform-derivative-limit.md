# Derivatives pass to locally uniform limits

Let Omega⊆R^d be open, f_n:Omega→R or C differentiable, f_n(x)→f(x) at every x, and Df_n→G locally uniformly in the operator norm. Then f is differentiable and Df=G.

## Proof sketch

Apply the locally uniform derivative-limit theorem to sequences with real Euclidean source. Its difference-quotient estimates compare nearby points uniformly, then pass through the two limits.

## Depends on

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean), hasFDerivAt_of_tendstoLocallyUniformlyOn, lines396–408.
- Frédéric Paulin, Topologie, analyse et calcul différentiel, ENS course notes,2008–2009 — [source edition](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf), Porisme5.7,p.143; Theorem7.4 for the derivative-limit proof.
