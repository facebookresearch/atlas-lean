# Linear stochastic hybrid systems with exponential delays

A **linear stochastic hybrid system with exponential delays** consists of

- a finite set of locations and finitely many real variables $x_1, \dots, x_n$;
- for each location $\ell$ and each $i$ a positive integer $a_{\ell, i}$, the *slope* of $x_i$ in $\ell$;
- a finite set of edges, each with a source and a target location, a *guard*, which is a finite conjunction of linear inequalities, strict or not, between
  integer combinations of the variables and integers, and a set of variables that it *resets* to $0$.

For each location $\ell$, every point of $[0, \infty)^n$ satisfies the guard of at least one edge with source $\ell$. A **state** is a pair of a location and a
point of $[0, \infty)^n$.

From a state $(\ell, x)$ the system makes a random step: a delay $T$ is drawn from the exponential distribution with mean $1$, the point becomes
$x' = x + T (a_{\ell, 1}, \dots, a_{\ell, n})$, one of the edges with source $\ell$ whose guard holds at $x'$ is drawn uniformly, the variables that it
resets are set to $0$, and the location becomes the target of the edge. All draws are independent. So the states after $0, 1, 2, \dots$ steps form a Markov chain. For a state $s$ and a set $B$
of locations, $\Pr_s(\mathsf{F} B)$ is the probability that the chain started at $s$ visits a location in $B$.

The data are finite: a system, a state with rational coordinates and a set of locations are encoded as a word over a finite alphabet by listing the integers and rationals in binary, so these systems can be inputs of algorithms.

## Expansion

A good expansion links pages for Markov chains with general state space, and compares this class with the general definition in the literature, giving exact locations.

## Depends on

None.

## Proof depends on

None.

## Sources

- The class of systems is defined here.
