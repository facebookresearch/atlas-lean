# Successive Rejects survivor set

Begin with all $K\ge1$ arms. At each of the first
$K-1$ phases, sample each survivor up to the phase's cumulative quota and discard one whose
empirical mean is smallest. Ties are resolved by discarding the least-index minimizer.
The definition continues to erase an arm whenever the set is nonempty past the final phase.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3. The source chooses randomly among tied minima.
