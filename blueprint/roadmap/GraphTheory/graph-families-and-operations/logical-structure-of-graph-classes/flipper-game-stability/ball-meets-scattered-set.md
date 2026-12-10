# A radius ball meets a scattered set at most once

Let $r\in\mathbb N$ and let $Y$ be distance-$2r$ independent in a graph $H$. For every vertex $v$ of $H$, the closed ball of radius $r$ around $v$ contains at most one vertex of $Y$.

If two different vertices of $Y$ belonged to the ball, paths from them to $v$ would give a walk of length at most $2r$ between them, hence a path of length at most $2r$. This contradicts distance-$2r$ independence. In the Flipper strategy, $H$ is the graph after the predicted flips: Localizer cannot retain both of two such vertices in one ball.

## Depends on

- [Distance independence and flip-flatness](flip-flatness.md)

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, Definition 7, p. 128:9 (distance independence); §4, p. 128:16 (the radius argument for the last two vertices).
