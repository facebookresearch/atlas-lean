# Multiplicity of a two-level energy shell

Take $N\geq 1$ distinguishable sites, each with one state of energy $0$ and one of energy $\epsilon>0$. Suppose the total energy is the sum of the site energies. For an integer $0\leq r\leq N$, the shell of energy $r\epsilon$ has multiplicity $\binom Nr$.

Under the equal-probability postulate for an isolated equilibrium system on this shell, each configuration in it has probability $1/\binom Nr$ and all other configurations have probability zero. Its Gibbs entropy $-k_B\sum_x p(x)\log p(x)$ equals $k_B\log\binom Nr$, where $k_B>0$, the logarithm is natural and $0\log 0=0$. No ensemble is defined by conditioning on an empty shell.

## Counting the configurations

A microstate specifies the state at **every** site. Recording only the energy forgets which sites are excited. Map a configuration to its set of excited sites: every $r$-element subset gives one configuration and conversely. The gap is positive, so different excitation counts really do give different energies. Substitution of the uniform probabilities into $-k_B\sum_x p(x)\log p(x)$ gives the stated entropy, with $0\log 0=0$.

For three sites the four energies $0,\epsilon,2\epsilon,3\epsilon$ have multiplicities $1,3,3,1$. On the $\epsilon$ shell the three possible locations of the excitation have probability $1/3$ each: the energy is certain, but the site is not. On the ground shell there is just one configuration, so its entropy is zero.

## Depends on

- [Two-level system with energies zero and a positive gap](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/two-level-energy.md)
- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md)

## Proof depends on

- [Fixed-size subsets with a prescribed overlap](../../Combinatorics/elementary-enumeration/fibre-and-double-counting/card-filter-powerset-card-inter-eq-choos.md): take the distinguished set to be empty and the prescribed overlap zero.
- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md)

## Sources

- David Tong, *Statistical Physics*, [§1.2 and §1.2.1, equations (1.1)–(1.2)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2): the postulate, multiplicity and Boltzmann entropy.
- Tong, [§1.2.3, “An Example: The Two State System”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2.SSS3): fixed sites, additive excitation energy and the binomial count; [§1.3.3, equation (1.30)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS3): Gibbs entropy and the uniform-shell case.
