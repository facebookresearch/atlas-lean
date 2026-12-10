# SK Gibbs measure

For $n$ sites with $0 < n$ and a real coupling $W_{ij}$ for each
pair of sites $i < j$ in `Fin n`, the zero-field Sherrington–Kirkpatrick Gibbs measure on the
configurations `Fin n → Bool`, with the inverse temperature absorbed into $W$: the probability
measure that gives a configuration $x$ the mass
$\exp\big(\sum_{i\lt j}W_{ij}\sigma_i\sigma_j\big)/Z_W$, where $\sigma_i$ is `spin (x i)`, equal to
$1$ if $x_i$ is true and to $-1$ otherwise, and $Z_W$ is the sum of these exponentials over all
configurations.

This definition follows the formal statement in the openai/math repository (`mass` at zero
field in `lean/ComparatorChallenges/SKHighTemperature.lean` at commit 3344da59, lines 17–32):
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L17-L32

## Sources

- M. Talagrand, *The Parisi formula*, Ann. of Math. 163 (2006), 221–263, Section 1, (1.1) and (1.14), for the model on $\{-1, 1\}^N$ and its Gibbs weights $\exp H_N(\sigma)$, written, as he says, without "the convention of physics to put a minus sign in front of the Hamiltonian".
