# Rougher–cleaner circuit with cleaner-tail recycle

Let the fresh valuable-material feed $f_0$ be positive. In a circuit where a rougher sends a fraction $r_1 \in [0, 1]$ of the valuable
material it receives to a cleaner, the cleaner sends a fraction $r_2 \in [0, 1]$ of what it receives to the final concentrate, and the
cleaner tails return to the rougher feed, the recycle gain is $r_1(1 - r_2)$. For $r_1(1 - r_2) < 1$, the steady rougher flow is
uniquely $f_0 / (1 - r_1(1 - r_2))$, which is positive, and the steady overall recovery, the concentrate flow divided by $f_0$, is

$$\frac{r_1 r_2}{1 - r_1(1 - r_2)} \in [0, 1].$$

When $r_1 = 1$ and $r_2 = 0$ the gain is one and there is no finite steady flow. These are fractions of the valuable material; they do
not determine the gangue or the grades, and flotation kinetics are outside this result.

## Expansion

Proof prerequisites:

- [Scalar recycle, purge and bypass loop](../process-material-balances/scalar-recycle-purge-and-bypass-loop.md)

## Sources

- *AMIT 135: Mill Operations*, Lesson 2, circuit mass balancing and the two-product formula, University of Alaska Fairbanks, <https://millops.community.uaf.edu/amit-135/amit-135-lesson-2/>.
