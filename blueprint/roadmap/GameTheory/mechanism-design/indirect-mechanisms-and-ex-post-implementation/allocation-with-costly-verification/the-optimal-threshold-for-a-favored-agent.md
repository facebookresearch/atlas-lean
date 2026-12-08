# The optimal threshold for a favored agent

Among [favored-agent mechanisms](favored-agent-mechanisms.md) with favored agent $i$, the unique optimal one, up to equivalence, has threshold $v^* = t_i^* - c_i$, with $t_i^*$ the [verification index](the-verification-index.md).

## Proof sketch

Fix the highest net report $x = \max_{j \ne i}(t_j - c_j)$ of the others. Thresholds $t_i^* - c_i$ and $v^* > t_i^* - c_i$ differ only when $t_i^* - c_i < x < v^*$, where the first gives $\mathbb E \max\{t_i - c_i, x\}$ and the second gives $\mathbb E(t_i)$ by favoring $i$ unchecked; since $t_i < t_i^*$ with positive probability, the first is strictly larger than $\mathbb E \max\{t_i, t_i^*\} - c_i = \mathbb E(t_i)$. A symmetric argument handles smaller thresholds, and indifference occurs only when the two thresholds give the same mechanism almost surely.

## Depends on

- [Favored-agent mechanisms](favored-agent-mechanisms.md)
- [The verification index](the-verification-index.md)

## Proof depends on

None.

## Sources

- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification", American Economic Review 104(12) (2014), 3779–3813, doi:10.1257/aer.104.12.3779, Section III, Theorem 2 and its proof (p. 3787).
