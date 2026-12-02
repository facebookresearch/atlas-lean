# Truthful revelation along the equilibrium path

Consider [sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md) under
Assumptions 1–3. A *direct submechanism* asks each individual to report his current type and allocates labour and consumption as a function of his
history of reports: its message space at each date is $\Theta \cup \{z^\emptyset\}$, keeping the null message $z^\emptyset$ (zero labour, zero
consumption) that every feasible submechanism contains, and it maps report histories $\theta^t \in \Theta^t$ to $[0, \bar l] \times \mathbb{R}_+$. If strategy profiles of the politician and the citizens
support a sustainable mechanism, then there are equilibrium strategy profiles in which

- the politician offers direct submechanisms along the equilibrium path,
- every citizen reports his type truthfully along the equilibrium path (and sends the null message $z^\emptyset$ off it), and the citizens
  replace the politician after any deviation,

and the equilibrium consumption and labour allocations and the politician's rents are the same as in the original equilibrium. So the
search for the best sustainable mechanism can be restricted to truthful direct mechanisms, although the politician cannot commit.

Proof idea: give each type history, under the direct mechanism, the allocation its best report obtained under the original mechanism;
truth telling is then optimal along the path because every alternative report gives an allocation another type obtained, which was
available under the original mechanism. With replacement after any deviation, the politician's best deviation is again expropriation of
current output, worth $v(F(K_t, L_t))$, at most the original deviation value, so [the no-expropriation constraint](sustainability-reduces-to-the-no-expropriation-constraint.md)
still holds and the new profiles form an equilibrium. Off the path every politician expropriates all output and pays no consumption, so the
citizens are indifferent between keeping and replacing him and replacement is a best response; given replacement and zero labour,
expropriating everything is optimal for an off-path politician; and with zero consumption, zero labour, the null message, is a best
response for every citizen.

## Depends on

- [Sustainable mechanisms with a self-interested politician](sustainable-mechanisms-with-a-self-interested-politician.md)

## Proof depends on

- [Sustainability reduces to the no-expropriation constraint](sustainability-reduces-to-the-no-expropriation-constraint.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): with $v' > 0$ from Assumption 3, $v$ is increasing, so expropriating everything is
  optimal for an off-path politician.

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.1, the definition of direct submechanisms, Definition 3 and Theorem 1 with its proof.
