# Decision procedure for chordality

The test returns true exactly when the input
graph admits a perfect elimination order. Its certificates explicitly list the maximal cliques'
tree edges, not merely a list of input vertices. Disconnected graphs can use edges of weight
zero between disjoint components; for connected inputs every tree edge has positive weight.

## Sources

- Blair and Peyton, [Theorem 3.3, p. 13](https://www.osti.gov/servlets/purl/6560471#page=16), for connected inputs. The implementation also admits zero-intersection links.
