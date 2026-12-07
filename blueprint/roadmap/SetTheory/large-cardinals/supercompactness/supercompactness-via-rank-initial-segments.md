# Supercompactness from embeddings of initial segments of the cumulative hierarchy

An uncountable cardinal $\kappa$ is [supercompact](supercompact-cardinal.md) if and only if for every ordinal $\eta > \kappa$ there are an ordinal $\alpha < \kappa$ and an elementary embedding $i : (V_\alpha, \in) \to (V_\eta, \in)$ that moves some ordinal and satisfies $i(\operatorname{crit}(i)) = \kappa$, where $\operatorname{crit}(i)$ is the least ordinal moved by $i$.

The characterization involves only set-sized structures, so it is a first-order statement about $\kappa$. In Schlicht's proof, a $|V_\eta|$-supercompactness embedding $j : V \to M$ with critical point $\kappa$ satisfies $V^M_\eta = V_\eta$ and $j \upharpoonright V_\eta \in M$, so in $M$ there is an embedding of an initial segment of the cumulative hierarchy into $V^M_{j(\eta)}$ sending its critical point to $j(\kappa)$, and elementarity of $j$ reflects this below $\kappa$. Conversely, an embedding $i$ of an initial segment $V_\beta$ into $V_\delta$ with $i(\operatorname{crit}(i)) = \kappa$ yields, through the sets $X$ with $i[\alpha] \in i(X)$, a normal fine ultrafilter in $V_\beta$ on $P_{\operatorname{crit}(i)}(\alpha)$ for a suitable $\alpha$, and elementarity of $i$ turns it into a normal fine ultrafilter on $P_\kappa(\gamma)$ for the given $\gamma \ge \kappa$ with $\delta = \gamma + \omega$.

## Depends on

- [Supercompact cardinal](supercompact-cardinal.md)

## Proof depends on

- [Ultrapowers of the universe by measures](../measures-and-ultrapowers/ultrapowers-of-the-universe.md), for the embedding form of supercompactness

## Sources

- P. Schlicht, *Lecture notes: Advanced topics in mathematical logic* (forcing and large cardinals), University of Bonn, summer semester 2016, version of May 4, 2016, <https://www.math.uni-bonn.de/ag/logik/teaching/2016SS/Advanced%20topics/2016%20Lecture%20notes%20on%20forcing.pdf>: §1.1, Theorem 1.1.28 with its proof, and Lemma 1.1.20.
