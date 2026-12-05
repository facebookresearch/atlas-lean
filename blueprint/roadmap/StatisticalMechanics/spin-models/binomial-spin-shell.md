# Multiplicity of a two-level energy shell

Fix $N\ge1$ labeled sites with one ground state and one excited state of energy $\epsilon>0$ above it. A configuration is a function $x:\{1,\ldots,N\}\to\{0,1\}$. Write $w(x)=\sum_i x(i)$ and $E(x)=\epsilon w(x)$. For a natural number $r\le N$, the shell $A_r=\{x:E(x)=r\epsilon\}$ has cardinality $\binom Nr$.

On this attained shell the microcanonical probability of $x$ is $1/\binom Nr$ if $w(x)=r$ and zero otherwise. For $k_B>0$ its Gibbs entropy is $k_B\log\binom Nr$, with natural logarithm and $0\log 0=0$. No probability law is obtained by conditioning on an empty shell.

## Counting the configurations

Because $\epsilon>0$, equality of the real energies $\epsilon w(x)=\epsilon r$ is equivalent to equality of the integer counts $w(x)=r$. The map from this shell to $r$-element subsets sends $x$ to $\{i:x(i)=1\}$. Its inverse sends a subset to its indicator function. These maps undo one another pointwise, so the shell has the claimed cardinality. For $0\le r\le N$ a subset exists (take the first $r$ sites). Write $M=\binom Nr>0$. The [finite shell law](finite-microcanonical-shell-law.md) gives mass $1/M$ at the $M$ states of the shell and zero elsewhere. In the Shannon sum the outside terms vanish; the remaining $M$ equal terms give $-k_B M(1/M)\log(1/M)=k_B\log M$. This proves the entropy formula directly from the masses. The counting bijection is independent of any equilibrium postulate.

To compute **all** multiplicities without enumerating configurations, use the [descending row update](two-level-shell-counts.md). For three sites the energies $0,\epsilon,2\epsilon,3\epsilon$ have multiplicities $1,3,3,1$. On the $\epsilon$ shell each possible location of the excitation has mass $1/3$; the energy itself has probability one. Both endpoint shells are singletons, so their entropies vanish. For $r>N$ there are no configurations with $r$ excitations: a zero count is not a normalized law.

## Depends on

- [Two-level system with energies zero and a positive gap](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/two-level-energy.md)
- [Microcanonical law on a finite energy shell](finite-microcanonical-shell-law.md)
- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md)

## Proof depends on

- [Fixed-size subsets with a prescribed overlap](../../Combinatorics/elementary-enumeration/fibre-and-double-counting/card-filter-powerset-card-inter-eq-choos.md): take the distinguished set to be empty and the prescribed overlap zero.
- [Microcanonical law on a finite energy shell](finite-microcanonical-shell-law.md): use its mass function, not a separate entropy identity.
- [Shannon entropy of a finite distribution](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/shannon-entropy.md): group its terms into those on the shell and those off it.

## Sources

- David Tong, *Statistical Physics*, [§1.2 and §1.2.1, equations (1.1)–(1.2)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2): the postulate, multiplicity and Boltzmann entropy.
- Tong, [§1.2.3, “An Example: The Two State System”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS2.SSS3): fixed sites, additive excitation energy and the binomial count; [§1.3.3, equation (1.30)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS3): Gibbs entropy and the uniform-shell case.
