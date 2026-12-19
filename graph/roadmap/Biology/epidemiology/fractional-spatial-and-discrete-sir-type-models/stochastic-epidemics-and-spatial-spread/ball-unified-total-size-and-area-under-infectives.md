# Ball's unified approach to total size and area under the infectives trajectory

For the general stochastic epidemic with arbitrary infectious-period distribution, a martingale argument gives a triangular linear system determining the distribution of the total size, and of the joint law of size and area under the infective trajectory, through the Laplace transform of the infectious period.

Let a closed population have $n$ initial susceptibles and $m\ge 1$ initial infectives, let infectives have i.i.d. infectious periods with Laplace transform $\phi(\theta)=\mathbb{E}e^{-\theta T}$, and let each infective make contacts with each susceptible at rate $\beta/N$, $\beta>0$, $N\ge 1$. Let $Z\in\{0,\dots,n\}$ be the total number of susceptibles ultimately infected.

**Theorem (Ball, 1986).** Under the hypotheses above, for each $k=0,1,\dots,n$,

$$
\mathbb{E}\left[\binom{n-Z}{k}\Big/\phi\Bigl(\frac{\beta k}{N}\Bigr)^{Z+m}\right]=\binom{n}{k},
$$

a triangular system in $\mathbb{P}(Z=j)$, $j=0,\dots,n$, that determines the law of $Z$; replacing $\phi(\beta k/N)$ by $\phi(\beta k/N+\theta)$ and inserting $e^{-\theta A}$, where $A$ is the total area under the infective trajectory, gives the corresponding system for the joint law of $(Z,A)$.

## Depends on

None.

## Proof depends on

- [Optional stopping for submartingales at a bounded stopping time](../../../../Probability/martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. General stochastic epidemic with i.i.d. infectious periods and its random-graph representation.
2. Construction of the martingale and optional stopping at the end of the epidemic.
3. Triangular system for the total size and its extension to the severity $A$.

## Sources

- [F. Ball, *A unified approach to the distribution of total size and total area under the trajectory of infectives in epidemic models*, Advances in Applied Probability 18 (1986), 289-310](https://doi.org/10.2307/1427301)
