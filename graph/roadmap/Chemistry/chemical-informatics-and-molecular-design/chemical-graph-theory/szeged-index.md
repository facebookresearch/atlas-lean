# Szeged index

The Szeged index of a connected graph is the sum, over its edges $uv$, of the number of vertices strictly closer to $u$ than to $v$ times the number strictly closer to $v$ than to $u$.

Let $G=(V,E)$ be a finite connected simple graph with $n\ge1$ vertices and path distance $d$. For an edge $e=uv\in E$ put

$$n_u(e)=|\{w\in V: d(w,u)<d(w,v)\}|,\qquad n_v(e)=|\{w\in V: d(w,v)<d(w,u)\}|.$$

Vertices equidistant from $u$ and $v$ are counted in neither set, while $u$ is counted in $n_u(e)$ and $v$ in $n_v(e)$, so both are at least $1$. The Szeged index is

$$Sz(G)=\sum_{e=uv\in E}n_u(e)\,n_v(e),$$

which does not depend on which end of each edge is called $u$. For $n=1$ the sum is empty and $Sz(G)=0$. If $G$ is a tree, $n_u(e)$ and $n_v(e)$ are the orders of the two components of $G-e$.

## Context

Graduate chemical graph theory. Gutman introduced the index to extend Wiener's edge-contribution formula for the Wiener index of trees to graphs containing cycles.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ivan Gutman, *A formula for the Wiener number of trees and its extension to graphs containing cycles*, Graph Theory Notes of New York 27 (1994) 9–15.
- S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*, Applied Mathematics Letters 9(5) (1996) 45–49. <https://doi.org/10.1016/0893-9659(96)00071-7>
