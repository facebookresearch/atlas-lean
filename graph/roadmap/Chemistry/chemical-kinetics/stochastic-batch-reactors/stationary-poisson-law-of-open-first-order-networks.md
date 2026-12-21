# Long-time means and stationary Poisson law of open first-order reaction networks

Let $d \ge 1$ and consider a reaction network on the species $S_1, \dots, S_d$ whose only reactions are
inflows, conversions and outflows:

- $\emptyset \to S_i$ with constant propensity $a_i \ge 0$ (the sum of the rate constants if there are several such reactions);
- $S_i \to S_j$, for $i \ne j$, with propensity $\kappa_{ij} x_i$ in the state $x \in \mathbb{N}^d$, where $\kappa_{ij} \ge 0$;
- $S_i \to \emptyset$ with propensity $\mu_i x_i$, where $\mu_i \ge 0$.

A zero rate constant means that the reaction is absent. Let $X$ be the count process of the network, the solution
of its random time-change equations driven by independent unit-rate Poisson processes, with an initial state
$X(0) \in \mathbb{N}^d$ independent of them, as for the
[first-order networks of the moment equations](moment-equations-of-first-order-reaction-networks.md), of which
this network is a special case. There $a = (a_1, \dots, a_d)$, and $A$ is the $d \times d$ matrix with entries
$A_{ji} = \kappa_{ij}$ for $j \ne i$ and $A_{ii} = -\mu_i - \sum_{j \ne i} \kappa_{ij}$. Assume:

- every species can be converted into every other one: for all $i \ne j$ there are indices
  $i = i_0, i_1, \dots, i_n = j$ with $\kappa_{i_{r-1} i_r} > 0$ for $r = 1, \dots, n$;
- the network is open: $a_i > 0$ for some $i$, and $\mu_j > 0$ for some $j$.

Then:

1. $A$ is invertible, and $e^{tA} \to 0$ as $t \to \infty$;
2. for every initial law with $\mathbb{E}[X_i(0)] < \infty$ for all $i$,
   $\mathbb{E}[X(t)] = e^{tA}\, \mathbb{E}[X(0)] + A^{-1}\bigl(e^{tA} - I\bigr) a \to -A^{-1} a$ as $t \to \infty$;
3. the law of independent Poisson counts whose means are the coordinates of $-A^{-1} a$, the
   [product-form Poisson law](../product-form-laws-on-stoichiometric-compatibilit/poisson-pmf.md) with mean
   vector $-A^{-1} a$, is the unique stationary distribution of $X$: started from it, $X$ is a stationary process,
   and no other law on $\mathbb{N}^d$ has this property.

For one species ($d = 1$) the connectivity assumption is empty, the network is $\emptyset \to S_1 \to \emptyset$
with $a_1 > 0$ and $\mu_1 > 0$, $A = -\mu_1$, and the stationary law is the Poisson law with mean $a_1 / \mu_1$.

## Depends on

- [Mean and second-moment equations of first-order reaction networks](moment-equations-of-first-order-reaction-networks.md)
- [Product-form Poisson law as a probability mass function](../product-form-laws-on-stoichiometric-compatibilit/poisson-pmf.md)

## Proof depends on

- [Mean and second-moment equations of first-order reaction networks](moment-equations-of-first-order-reaction-networks.md)
- [Time-dependent product-form Poisson distributions and dynamical restricted complex balance](../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/product-form-stationary-distributions/time-dependent-product-form-poisson-distributions-and-dynamical-restricted-complex-balance.md)
- [Stochastic deficiency zero theorem](../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stochastic-deficiency-zero-theorem.md)
- [Invariant laws and positive recurrence for countable continuous-time chains](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)

## Remarks

The source's claims beyond the statement above. In such a network each molecule, whether present at time $0$ or
arriving later, evolves independently of the others until it exits, so independent Poisson initial counts remain
independent Poisson counts at every time, with means $\mathbb{E}[X(t)]$. The source also treats the closed case,
with conversions only: a multinomial initial law with $n$ trials and cell probabilities $p(0)$ remains
multinomial with cell probabilities $p(t) = e^{tA} p(0)$, and the multinomial law with the limit cell
probabilities is stationary (Anderson and Kurtz 2011, §3.4). The limit cell probabilities are unique when every
species can be converted into every other one, and more generally when the conversion graph has a single
terminal class; otherwise they need not be unique.

Other pages state these related results. The
[time-dependent product-form Poisson theorem](../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/product-form-stationary-distributions/time-dependent-product-form-poisson-distributions-and-dynamical-restricted-complex-balance.md)
states when a product-form Poisson initial law stays product-form Poisson, by a condition on the complexes with at
least two molecules only, and the
[stochastic deficiency zero theorem](../../../Biology/systems-biology/stochastic-reaction-networks-and-simulation/stochastic-reaction-networks/stochastic-complex-balance-and-deficiency-zero/stochastic-deficiency-zero-theorem.md)
gives product-form stationary laws for weakly reversible networks of deficiency zero. The network here is one:
its complexes $\emptyset, S_1, \dots, S_d$ form one linkage class, every reaction lies on a cycle through
$\emptyset$, and the reaction vectors span $\mathbb{R}^d$. So clause 3 is also the case of that theorem whose
irreducible component is all of $\mathbb{N}^d$, with $-A^{-1} a$ as the complex-balanced equilibrium. Read as an
open network of infinite-server stations, as the source reads it, the network also falls under the
infinite-server case of the
[station occupancies in an open BCMP network](../../../Probability/queueing-theory/product-form-networks/bcmp-open-station-occupancies.md).
For one species, the
[Poisson limit of the immigration–death chain](../../../Probability/markov-chains/birth-death-processes/tendsto-immigration-death-law.md)
gives the convergence of the whole law from every initial state.

## Sources

- D. F. Anderson and T. G. Kurtz, *Continuous time Markov chain models for chemical reaction networks*, in
  H. Koeppl, G. Setti, M. di Bernardo and D. Densmore (eds.), *Design and Analysis of Biomolecular Circuits*,
  Springer, New York (2011), pp. 3–42, <https://doi.org/10.1007/978-1-4419-6766-4_1>, authors' copy:
  <https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf>, §3.4: the network of inflows,
  conversions and outflows read as an infinite-server queueing network, the invertibility of $A$ and
  $e^{tA} \to 0$ under the connectivity and openness assumptions, the limit $-A^{-1} a$ of the means through
  (3.9), and the stationary law of independent Poisson counts with mean $-A^{-1} a$.
