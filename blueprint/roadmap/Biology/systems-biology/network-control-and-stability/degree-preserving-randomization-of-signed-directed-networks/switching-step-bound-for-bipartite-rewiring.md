# Switching-step bound for bipartite rewiring

This page gives the estimated number of switching steps that the switching algorithm needs when it rewires a bipartite network of any size. It treats an accuracy given as a number of edges and an accuracy given as a relative error.

Let $B = (S, D, E)$ be a bipartite network with $t = |S||D|$ possible edges and density $d = |E|/t$, rewired by the switching algorithm of [Functional-connectivity-preserving rewiring via bipartite networks](functional-connectivity-preserving-rewiring-via-bipartite-networks.md). In each switching step, two edges $(u, v)$ and $(w, z)$ are randomly selected from $E$. They are replaced with $(u, z)$ and $(w, v)$ if these two new edges are not already contained in $E$, and the step is then successful. Let $p_r$ be the probability that a switching step succeeds. Let $x^{(k)}$ be the number of edges shared by $B$ and its rewired version after $k$ switching steps, and $\bar x$ the expected number of shared edges once the Markov chain underlying the switching algorithm has reached its stationary distribution. The source monitors convergence of this chain by the distance $|x^{(k)} - \bar x|$, and estimates the number of steps $N$ at which the overlap reaches its plateau. The accuracy $\epsilon$ of this estimate is the targeted distance from $\bar x$, counted in edges. A relative error $\delta$ is the same accuracy given as a fraction of the edges.

**Proposition.** The lower bound on the number of switching steps, estimated as the plateau time of the overlap at accuracy $\epsilon$, is
$$N = \frac{|E|(1 - d)}{2p_r}\,\ln\!\left(\frac{|E|}{\epsilon} - \frac{|E|^2}{\epsilon t}\right).$$
Under a uniform degree distribution $p_r = (1-d)^2$, and the bound becomes
$$N = \frac{|E|}{2(1 - d)}\,\ln\!\left(\frac{|E|}{\epsilon} - \frac{|E|^2}{\epsilon t}\right), \qquad\text{which for } \epsilon = 1 \text{ is } N = \frac{|E|}{2(1-d)}\ln\big[(1 - d)|E|\big].$$
Writing the tolerance as a relative error $\delta$, $\epsilon = |E|\delta$, gives a bound linear in the number of edges:
$$N = \frac{|E|(1-d)}{2p_r}\,\ln\frac{1-d}{\delta}, \qquad\text{and for } p_r = (1-d)^2,\quad N = \frac{|E|}{2(1 - d)}\ln\frac{1 - d}{\delta}.$$

An absolute tolerance of one edge is a relative error below $0.01\%$ for $|E| > 10\,000$, but it is $1\%$ for $|E| = 100$. The default $\delta = 5 \times 10^{-5}$ corresponds to one edge when $|E| \approx 20\,000$.

## Depends on

- [Functional-connectivity-preserving rewiring via bipartite networks](functional-connectivity-preserving-rewiring-via-bipartite-networks.md)

## Proof depends on

None.

## Expansion

The general bound can be read as the time for an exponential approach of the overlap to its stationary value. This is an approximation of the trend of the overlap, not a guarantee for every realized value of $x^{(k)}$. Set

$$x^{(k)} - \bar x \approx (|E| - \bar x)\exp\!\left(-\frac{2p_r\,k}{|E|(1-d)}\right), \qquad \bar x = \frac{|E|^2}{t} = d|E|,$$

equal to $\epsilon$ and solve for $k$. This gives the displayed $N$, because $|E| - \bar x = |E|(1 - d)$. Here $\bar x = d|E|$ is the expected overlap when each original edge is present in a random network with probability $d$. The substitution $\epsilon = |E|\delta$ cancels $|E|$ inside the logarithm, so $N = \Omega_\delta |E|$ with $\Omega_\delta = (1-d)(\ln(1-d) - \ln\delta)/(2p_r)$. This factor depends only on density, tolerance and success probability.

## Sources

- F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542, Methods (Switching-algorithm lower bound for bipartite networks of any size, Eqs. 1–4), <https://doi.org/10.1186/s12859-016-1402-1> (PMC5168876).
