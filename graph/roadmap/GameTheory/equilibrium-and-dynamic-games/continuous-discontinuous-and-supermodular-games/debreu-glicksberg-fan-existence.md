# Debreu–Glicksberg–Fan continuous game equilibrium existence theorem

In 1952 Fan and, independently, Glicksberg extended Kakutani's fixed point theorem from Euclidean spaces to locally convex topological vector spaces, and Glicksberg used the extension to prove that every game with compact Hausdorff strategy spaces and continuous payoffs has an equilibrium in mixed strategies. In the same year Debreu proved existence of an equilibrium for a social system, in which the actions available to each agent may depend on the actions of the others. Fan's fixed point theorem yields existence of pure equilibria for continuous games on compact convex subsets of locally convex spaces with payoffs quasiconcave in each player's own strategy.

## Statement

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finitely many players.

1. **Fixed point theorem.** Let $K$ be a nonempty compact convex subset of a locally convex Hausdorff topological vector space, and let $\Phi$ be a correspondence from $K$ to $K$ with nonempty convex values and closed graph. Then there is $x\in K$ with $x\in\Phi(x)$.
2. **Pure strategy equilibrium.** Suppose every $S_i$ is a nonempty compact convex subset of a locally convex Hausdorff topological vector space, every $u_i$ is continuous on $S$, and every $u_i$ is quasiconcave in $s_i$. Then $G$ has a pure Nash equilibrium $s^{\ast}$, that is, $u_i(s^{\ast})\ge u_i(s_i,s^{\ast}_{-i})$ for all $i\in N$ and $s_i\in S_i$. In particular this holds when every $S_i$ is a nonempty compact convex subset of a Euclidean space.
3. **Mixed strategy equilibrium.** Suppose every $S_i$ is a nonempty compact Hausdorff space and every $u_i$ is continuous on $S$. Then there are regular Borel probability measures $\sigma^{\ast}_i\in\Delta(S_i)$ such that, for every $i\in N$ and every $\sigma_i\in\Delta(S_i)$,

    $$
    \int_S u_i\mathrm{d}(\sigma^{\ast}_1\otimes\cdots\otimes\sigma^{\ast}_n)\ge\int_S u_i\mathrm{d}(\sigma^{\ast}_1\otimes\cdots\otimes\sigma_i\otimes\cdots\otimes\sigma^{\ast}_n).
    $$

## Depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)
- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)
- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Proof depends on

- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)

## Expansion

- Extend Kakutani's theorem to locally convex spaces: approximate the correspondence on finite-dimensional sections of $K$ using convex neighborhoods of zero, apply the Euclidean theorem, and pass to a limit by compactness and the closed graph.
- Berge's maximum theorem: for continuous $u_i$ on compact $S$ the best-reply correspondence $B_i$ has nonempty values and closed graph, and quasiconcavity in $s_i$ makes its values convex; apply the fixed point theorem to $s\mapsto\prod_i B_i(s_{-i})$.
- For the mixed statement, show that $\Delta(S_i)$ is a compact convex subset of the dual of $C(S_i)$ with the weak-$\ast$ topology, and that the product-measure payoff is jointly continuous and affine in each $\sigma_i$.

## Sources

- Gerard Debreu, "A Social Equilibrium Existence Theorem", *Proceedings of the National Academy of Sciences* 38(10):886–893, 1952, [doi:10.1073/pnas.38.10.886](https://doi.org/10.1073/pnas.38.10.886).
- Ky Fan, "Fixed-point and minimax theorems in locally convex topological linear spaces", *Proceedings of the National Academy of Sciences* 38(2):121–126, 1952, [doi:10.1073/pnas.38.2.121](https://doi.org/10.1073/pnas.38.2.121).
- I. L. Glicksberg, "A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points", *Proceedings of the American Mathematical Society* 3(1):170–174, 1952, [doi:10.1090/s0002-9939-1952-0046638-5](https://doi.org/10.1090/s0002-9939-1952-0046638-5).
