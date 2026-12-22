# Stochastic networks with absolute concentration robustness extinguish non-terminal complexes

Let a reaction network have finitely many species $S$ and reactions $y \to y'$, with complexes in $\mathbb{N}^S$. A complex $y$ is *terminal* if every complex reachable from $y$ by a directed path of reactions reaches $y$ back, and *non-terminal* if it is a complex of the network that is not terminal; it is *turned off* at a state $x \in \mathbb{N}^S$ if $x_s < y_s$ for some species $s$. A state $x$ is *recurrent* if every state reachable from $x$ by firing reactions, a reaction $y \to y'$ moving a state $z$ with $y \le z$ to $z - y + y'$, reaches $x$ back. Suppose that

1. the network is conservative: some $w \in \mathbb{R}^S$ with positive entries is orthogonal to every reaction vector $y' - y$;
2. it has deficiency one;
3. for some positive rate constants $k$, its deterministic mass-action system has a positive equilibrium: some $c \in \mathbb{R}^S$ with positive entries has mass-action vector field $0$ at $c$;
4. there are two distinct non-terminal complexes $y_1 \ne y_2$ with $y_2 \le y_1$ componentwise.

Then every non-terminal complex is turned off at every recurrent state.

## Remarks

Anderson, Enciso and Johnston (Section 3 and Theorem 2) consider the stochastic model of such a network with any stoichiometrically admissible kinetics, and prove that all non-terminal complexes are turned off at each positive recurrent state. Their condition $y_1 \ll y_2$, "$y_1$ is dominated by $y_2$", is $(y_2)_i \le (y_1)_i$ for every species $i$; two complexes that differ in only one species are a special case, and this is the structural condition of the deterministic [absolute concentration robustness theorem](../../chemical-reaction-network-theory/absolute-concentration-robustness-shinar-feinberg.md), their Theorem 1. With admissible kinetics the chain jumps from $x$ to $x - y + y'$ exactly for the reactions with $y \le x$, and for a conservative network the states reachable from $x$ form a finite set, so a state is positive recurrent if and only if it is recurrent in the sense above.

Hence a trajectory is absorbed with probability one by a set of states on which all non-terminal complexes are turned off ([the absorption statement](stochastic-complex-balance-and-deficiency-zero/extinction-of-stochastic-absolute-concentration-robust-networks.md)), and in particular the reactions out of $y_1$ and $y_2$ have zero propensity: the stochastic model of such a network goes extinct where its deterministic model is robust. That the robustness reappears in quasi-stationary distributions is observed for the two examples studied in Section 4 of the source and is not part of the theorem.

## Sources

- D. F. Anderson, G. A. Enciso and M. D. Johnston, Stochastic analysis of biochemical reaction networks with absolute concentration robustness, J. R. Soc. Interface 11 (2014), 20130943, Theorems 1 and 2. <https://arxiv.org/abs/1310.3761>
