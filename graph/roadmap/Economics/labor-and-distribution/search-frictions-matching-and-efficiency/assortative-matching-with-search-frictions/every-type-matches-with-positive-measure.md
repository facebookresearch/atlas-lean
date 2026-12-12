
# Every type matches with a set of positive measure

In the [marriage model with search frictions](search-equilibrium-in-the-ntu-marriage-model.md), assume Assumption 1: $f(x, y)$ is strictly increasing in $y$. Then in every search equilibrium the matching set $M(x)$ has positive Lebesgue measure for every type $x > 0$, and $M(0)$ is nonempty.

## Depends on

- [Search equilibrium in the marriage model with nontransferable utility](search-equilibrium-in-the-ntu-marriage-model.md)

## Proof depends on

- [Higher types have larger opportunity sets](opportunity-sets-increase-with-type.md): used in the first part. Suppose $x > 0$ and $M(x)$ has measure zero. Then both integrals in the (values) formula vanish, so $V(x) = 0$, and $f > 0$ gives $A(x) = [0, 1]$; hence $\Omega(x) = M(x)$ has measure zero. For $y \le x$, the cited page gives $\Omega(y) \subseteq \Omega(x)$, so $M(y) \subseteq \Omega(y)$ has measure zero and, as before, $V(y) = 0$ and $A(y) = [0, 1] \ni x$. Thus every $y \le x$ lies in $\Omega(x)$, so $\Omega(x) \supseteq [0, x]$ has measure at least $x > 0$, a contradiction. *Second part.* If $M(0)$ were empty, then $V(0) = 0$ and $A(0) = [0, 1]$; in particular $0 \in A(0)$, so $0 \in \Omega(0)$ and $0 \in M(0)$, a contradiction.

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Lemma 3 (everyone matches) and its proof.
