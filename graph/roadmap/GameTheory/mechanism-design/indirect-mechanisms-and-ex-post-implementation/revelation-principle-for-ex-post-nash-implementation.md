# Revelation principle for ex-post Nash implementation

Let utilities be private-valued: agent $i$ of type $\theta_i$ values an outcome $o$, an alternative together with a payment vector, at $u_i(\theta_i, o)$, which depends on no other agent's type. Suppose an indirect mechanism with outcome $(a(x), \mathrm{pay}(x))$ at the action profile $x$ implements a social choice function $f$ in ex-post Nash equilibrium $s$: $a(s(t)) = f(t)$ for every type profile $t$, where $s(t) = (s_j(t_j))_j$. Then the direct mechanism $d(t) = (a(s(t)), \mathrm{pay}(s(t)))$ on reported types has truthful reporting as an ex-post Nash equilibrium, is dominant-strategy incentive compatible, implements $f$, and charges the equilibrium payments $\mathrm{pay}(s(t))$. Moreover, the direct mechanism on reported utility functions, in which each agent $i$ reports a utility function $u_i(\theta_i, \cdot)$ of one of its types and which plays $d$ at a type profile with the reported utility functions (one type chosen for each utility function), is dominant-strategy incentive compatible. With finitely many agents, each with finitely many types, every ex-post Nash equilibrium is also a Bayes–Nash equilibrium for every prior.

## Depends on

- [Dominant-strategy incentive compatibility](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Proof sketch

Compose the mechanism with $s$; a profitable misreport would translate into a profitable deviation within the range of $s$, contradicting the ex-post condition. Averaging the ex-post inequality over opponents' types gives the Bayes–Nash condition. The ex-post Nash equilibrium in the statement is the one of a game with incomplete information, dominant-strategy and ex-post Nash equilibria.

## Proof depends on

- [Revelation principle (dominant strategies)](../revelation-principle/revelation-principle-dominant-strategy.md)

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007.
- Partha Dasgupta, Peter Hammond and Eric Maskin, "The Implementation of Social Choice Rules: Some General Results on Incentive Compatibility", The Review of Economic Studies, 1979.
