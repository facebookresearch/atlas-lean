# The exponential mechanism over a measure space

Let $\mathcal D$ be a set of inputs, $\mathcal R$ a range with a base measure $\mu$ normalized to $\mu(\mathcal R) = 1$, and $q : \mathcal D^n \times \mathcal R \to \mathbb R$ a score. A randomized mechanism $M$ on $\mathcal D^n$ gives *$\varepsilon$-differential privacy* if for all inputs $d_1, d_2$ differing in a single coordinate and all measurable $S \subseteq \mathcal R$, $\Pr[M(d_1) \in S] \le e^{\varepsilon} \Pr[M(d_2) \in S]$. The *exponential mechanism* $\mathcal E_q^\varepsilon(d)$ outputs $r$ with density proportional to $\exp(\varepsilon q(d, r))$ with respect to $\mu$, assuming the normalizing integral is finite; it generalizes [the finite-range exponential mechanism](../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism.md). The *sensitivity* $\Delta q$ is the largest change of $q(\cdot, r)$, over all $r$, between inputs differing in one coordinate, and $\mathrm{OPT} = \max_r q(d, r)$.

## Depends on

- [The exponential mechanism](../../../../ComputerScience/cryptography/laplace-and-exponential-mechanisms/exp-mechanism.md)

## Proof depends on

None.

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 1, Definition 1, and Section 3, Definition 2 (pp. 94, 97–98).
