# Harwood-Ritchey Copolymer Run Number Theorem

Under the terminal model of binary copolymerization, the monomer sequence along a chain is a two-state Markov chain whose mean run lengths are $1 + r_1 X$ and $1 + r_2/X$, so the run number, the number of runs per 100 units, is $R = 200/(2 + r_1 X + r_2/X)$.

Model. Fix reactivity ratios $r_1, r_2 \ge 0$ and a constant feed ratio $X = [M_1]/[M_2] \in (0,\infty)$, as in [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md). In the terminal model, a chain ending in $M_1$ adds $M_1$ with probability $p_{11} = k_{11}[M_1]/(k_{11}[M_1] + k_{12}[M_2])$, and similarly for the other cases, so the sequence of units $U_1, U_2, \dots \in \{1,2\}$ is a Markov chain with

$$
p_{11} = \frac{r_1 X}{1 + r_1 X}, \qquad p_{12} = \frac{1}{1 + r_1 X}, \qquad p_{22} = \frac{r_2}{r_2 + X}, \qquad p_{21} = \frac{X}{r_2 + X} .
$$

A run is a maximal block of consecutive equal units. For $n \ge 1$ let $\mathcal{R}_n$ be the number of runs among $U_1, \dots, U_n$.

Theorem. For any initial distribution of $U_1$, the lengths of successive $M_1$-runs are i.i.d. geometric with mean $1/p_{12}$ and those of $M_2$-runs are i.i.d. geometric with mean $1/p_{21}$, so the number-average run lengths are

$$
\bar N_1 = 1 + r_1 X, \qquad \bar N_2 = 1 + \frac{r_2}{X} .
$$

Moreover, almost surely,

$$
R := \lim_{n \to \infty} \frac{100\, \mathcal{R}_n}{n} = \frac{200}{\bar N_1 + \bar N_2} = \frac{200}{2 + r_1 X + r_2/X} .
$$

In particular $R \le 100$, with equality exactly for perfectly alternating sequences ($r_1 = r_2 = 0$), and the ideal random case $r_1 = r_2 = 1$, $X = 1$ gives $R = 50$.

## Context

The run number connects reactivity ratios to sequence statistics measurable by NMR, and it is the standard single-number descriptor of how blocky or alternating a copolymer is.

## Depends on

- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Proof depends on

- [Mayo–Lewis Copolymer Composition Equation with Skeist Drift](mayo-lewis-copolymer-composition.md)

## Expansion

The transition probabilities follow by dividing the terminal-model propagation rates by their sums and expressing them through $r_1 = k_{11}/k_{12}$, $r_2 = k_{22}/k_{21}$ and $X$. By the strong Markov property, an $M_1$-run continues with probability $p_{11}$ at each step independently, so its length is geometric with mean $1/(1 - p_{11}) = 1 + r_1 X$, and similarly for $M_2$-runs. Since $p_{12}, p_{21} > 0$ the chain is irreducible with stationary law $\pi_1 = p_{21}/(p_{12} + p_{21})$, and a new run starts at each switch, so the ergodic theorem gives $\mathcal{R}_n/n \to \pi_1 p_{12} + \pi_2 p_{21} = 2p_{12}p_{21}/(p_{12} + p_{21}) = 2/(\bar N_1 + \bar N_2)$ almost surely. Prerequisites are the strong Markov property, geometric sojourn laws, and the ergodic theorem for finite irreducible Markov chains (or the renewal-reward theorem for alternating runs).

## Sources

- H. J. Harwood and W. M. Ritchey, The characterization of sequence distribution in copolymers, J. Polym. Sci. B Polym. Lett. 2 (1964), 601-607. [doi:10.1002/pol.1964.110020607](https://doi.org/10.1002/pol.1964.110020607)
