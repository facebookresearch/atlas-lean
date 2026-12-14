# Kushilevitz–Mansour: randomized radio broadcast needs Ω(D log(N/D)) expected time

For every randomized broadcast protocol for radio networks there is a network with $N$ nodes and diameter $D$ on which the expected time to broadcast a message is $\Omega(D \log(N/D))$; for $D \le N^{1-\varepsilon}$ with a constant $\varepsilon > 0$ this is $\Omega(D \log N)$.

**Theorem (Kushilevitz and Mansour, 1998).** Consider radio networks: graphs whose nodes are processors operating in synchronous rounds, in each of which a node either transmits or listens, a listening node receiving a message exactly when precisely one of its neighbours transmits and being unable to distinguish a collision of several transmissions from silence. A *randomized broadcast protocol* is a randomized distributed algorithm that, run at the nodes of any such network without knowledge of its topology, delivers a message from a source node to all nodes. Then there is a constant $c > 0$ such that for all $N$ and $D$ with $2 \le D \le N/2$ and every randomized broadcast protocol, there exists a network with $\Theta(N)$ nodes and diameter $\Theta(D)$ in which the expected time to broadcast a message is at least $c\, D \log(N/D)$. The bound concerns the expected broadcast time; it does not by itself give a lower bound on a deadline met with high probability. In particular, for every constant $\varepsilon > 0$ and every $D \le N^{1 - \varepsilon}$ the bound is $\Omega(D \log N)$, which is tight.

## Expansion

The lower-bound networks are layered: the source is followed by about $D$ layers, and the protocol, not knowing the network, cannot tell which nodes of a layer are connected to the next one. To pass the message to the next layer, the protocol must at some round have exactly one transmitting node among those connecting nodes, and a protocol that does not know how many there are can achieve this in a given round only with probability depending on how well its transmission probabilities match the size. Choosing the sizes of the connecting sets from about $\log(N/D)$ different scales forces an expected $\Omega(\log(N/D))$ rounds per layer, and summing over the $D$ layers gives the bound. The special case $D \le N^{1-\varepsilon}$ follows since then $\log(N/D) \ge \varepsilon \log N$.

Key unstated prerequisites needed before this node is ready for formalization:

- The radio network model of the source, including its collision conventions and what the nodes know (for instance $N$ and $D$).
- The class of randomized broadcast protocols and the expected broadcast time as a function of the network and the protocol's randomness.
- The source's admissible range of the parameters $N$ and $D$ for which the network exists.
- The layered lower-bound construction and the per-layer bound on the success probability of a round in terms of the protocol's transmission probabilities.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eyal Kushilevitz and Yishay Mansour, "An $\Omega(D \log(N/D))$ lower bound for broadcast in radio networks", SIAM Journal on Computing 27(3) (1998), 702–712, [https://doi.org/10.1137/s0097539794279109](https://doi.org/10.1137/s0097539794279109) (main theorem, stated in the abstract).
