# Wagner-Nelson fraction-absorbed theorem

For one-compartment disposition with first-order elimination, the amount absorbed by time $t$ is $V(C(t)+k\int_0^tC)$ for any absorption kinetics; when absorption is positive, normalizing gives the fraction absorbed.

Let drug disposition be one-compartment with volume $V>0$ and first-order elimination rate constant $k>0$, let drug enter by absorption at a nonnegative integrable rate starting from $C(0)=0$, and let the plasma concentration $C$ be continuous and integrable on $[0,\infty)$ with $C(t)\to0$. Let $X_A(t)$ be the amount absorbed by time $t$.

**Theorem (Wagner and Nelson, 1963).** Under the hypotheses above, for all $t\ge0$,

$$
X_A(t)=V\Bigl(C(t)+k\int_0^tC(s)\,ds\Bigr),\qquad X_A(\infty)=Vk\int_0^\infty C(s)\,ds .
$$

If $\int_0^\infty C>0$, then $X_A(t)/X_A(\infty)$ is nondecreasing from $0$ to $1$ and is computed from $C$ alone, without any assumption on the absorption kinetics.

## Depends on

None.

## Proof depends on

- [Duhamel form of the drug concentration](../../one-compartment-linear-pharmacokinetics/drug-concentration-eq-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mass balance for absorbed drug in a one-compartment body with first-order elimination
2. Integration from zero to t giving the amount absorbed for every admissible input
3. Normalization by a positive total absorbed amount and independence from the absorption kinetics

## Sources

- [J. G. Wagner and E. Nelson, *Per cent absorbed time plots derived from blood level and/or urinary excretion data*, J. Pharm. Sci. 52 (1963), 610-611](https://doi.org/10.1002/jps.2600520629)
