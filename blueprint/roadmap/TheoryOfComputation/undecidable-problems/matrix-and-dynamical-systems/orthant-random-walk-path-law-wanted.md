# Path laws of a constrained homogeneous random walk in the nonnegative orthant

For a
constrained homogeneous random walk `W` (`Cslib.Decidability.OrthantRandomWalk`), the predicate
holds exactly for the probability laws on trajectories `ℕ → (Fin d → ℕ)` whose conditional
distribution of the next state, given the entire finite history, is `W`'s one-step transition
from the current state (`W.toDTMC`), almost everywhere under the history law. The initial
distribution is unrestricted, and histories of probability zero impose no condition. A
deterministic walk is one with `W.Deterministic`.

Gamarnik (§3) specifies that “the next state is chosen to be $Q(t)+\Delta$ with probability
$p(\Lambda,\Delta)$” on face $\Lambda$; Poonen (§11) assumes rational probabilities for these
increments. The condition above expresses that one-step rule as a test on a supplied trajectory law
with unrestricted initial distribution.

## Sources

- David Gamarnik, "On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks", *Mathematics of Operations Research* 32(2) (2007), 257–265, doi:10.1287/moor.1060.0247, arXiv:math/0204268v1, Section 3; Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (2014), 211–241, doi:10.1017/CBO9780511756306.015, arXiv:1204.0299v2, Section 11.
