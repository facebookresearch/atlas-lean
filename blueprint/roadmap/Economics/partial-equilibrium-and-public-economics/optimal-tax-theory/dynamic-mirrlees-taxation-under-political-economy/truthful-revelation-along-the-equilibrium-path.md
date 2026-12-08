# Truthful revelation along the equilibrium path

Consider [sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md) under
Assumptions 1–3. A *direct submechanism* asks each individual to report his current type and allocates labour and consumption as a function of his
history of reports: its message space at date $t$ is $Z_t = \Theta \cup \{z^\emptyset\}$ (so it contains $z^\emptyset$, as $\mathcal M_t$ requires), and it maps report histories in $(\Theta \cup \{z^\emptyset\})^t$ to $[0, \bar l] \times \mathbb{R}_+$, assigning zero labour and consumption from the first null report $z^\emptyset$ on. If strategy profiles of the politician and the citizens
support a sustainable mechanism, then there are equilibrium strategy profiles in which

- the politician offers direct submechanisms along the equilibrium path,
- every citizen reports his type truthfully along the equilibrium path (and sends the null message $z^\emptyset$ off it), and the citizens
  replace the politician after any deviation,

and the equilibrium consumption and labour allocations and the politician's rents are the same as in the original equilibrium. So the
search for the best sustainable mechanism can be restricted to truthful direct mechanisms, although the politician cannot commit.

Proof: the source's proof of Theorem 1, which is not reproduced here.

## Depends on

- [Sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md)

## Proof depends on

- [Sustainability and the no-expropriation constraint](sustainability-reduces-to-the-no-expropriation-constraint.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.1, the definition of direct submechanisms, Definition 3 and Theorem 1 with its proof. The page states Theorem 1 with $Z_t = \Theta \cup \{z^\emptyset\}$ (departing from the source's shorthand $Z_t = \Theta^t$) so that direct submechanisms contain $z^\emptyset$, as $\mathcal M_t$ requires, matching the null-message convention of [the direct-mechanism program](../sustaining-mechanisms-without-replacement/the-best-sustainable-mechanism-solves-the-direct-mechanism-program.md).
