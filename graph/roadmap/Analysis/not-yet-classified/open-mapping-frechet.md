# Open mapping theorem for Fréchet spaces and its consequences

Let $\Bbbk$ be $\mathbb R$
or $\mathbb C$. A Fréchet space over $\Bbbk$ is a locally convex topological vector space whose
topology is induced by a complete translation-invariant metric. Let $E,F$ be such spaces.

* Let $T:E\to F$ be continuous and linear. If $T$ is onto, it is open, its kernel $N$ is closed,
  and $E/N$ with the quotient topology is Fréchet. The map $x+N\mapsto Tx$ is then a linear
  homeomorphism onto $F$. If $T$ is not onto, its range is meagre in $F$. There exist Fréchet
  spaces and a continuous linear map between them whose range is not closed.
  The zero map from $E$ to $F$ is onto exactly when $F=\{0\}$.
* A continuous linear bijection has continuous inverse. If two complete norms on one vector
  space satisfy $\|x\|_2\le C\|x\|_1$ for all $x$ and some $C\ge0$, then for some $D\ge0$
  one has $\|x\|_1\le D\|x\|_2$ for all $x$.
* For any linear map $S:E\to F$, continuity is equivalent to closedness of its graph in
  $E\times F$. It is also equivalent to the following sequential test in the original topologies:
  if $x_n\to 0$ and $Sx_n\to y$, then $y=0$. Finally, it is equivalent to continuity from
  $\sigma(E,E')$ to $\sigma(F,F')$, where the primes denote continuous linear duals.

## Sources

- Frédéric Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf), ENS, 2008–2009: Definition 3.15(3), pp. 113–114 (invariant complete metric). The closed-subspace quotient result is posed as an exercise in E.45(i), p. 116, with solution pp. 119–120. Theorem 6.26, its proof and subsequent remark, Corollaries 6.27–6.28, Theorem 6.29 and its sequential criterion, and Proposition 6.30, pp. 197–199, give the open mapping, proper-range meagreness, norm and continuity results. For a bounded operator with nonclosed range see J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), Examples 5.3 and 5.28, pp. 92 and 104: the Volterra integral on the continuous functions on the unit interval, with the supremum norm. The zero-map surjectivity criterion is elementary, not a separate assertion by Paulin; it is proved over any nontrivially normed field in `MathlibExtTest/Analysis/LocallyConvex/FrechetOpenMapping.lean:45–54`.
