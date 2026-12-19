# Probabilistic lossy channel systems with loss on send

Start with the finite control, transitions $\delta$, channels, messages and
initial configuration of a communicating finite-state machine with perfect
FIFO channels. Equip it with a real loss probability $\lambda\in[0,1]$ and
a positive real weight $W(t)$ for each $t\in\delta$. Require an outgoing
send or empty operation at every control state, including unreachable ones.
There is no one-channel restriction.

At configuration $\gamma$, let $E(\gamma)$ consist of the outgoing
transitions whose guards hold. Choose $t\in E(\gamma)$ with probability

$$
\frac{W(t)}{\sum_{u\in E(\gamma)} W(u)}.
$$

The control always moves to the destination of $t$. A receive removes the
specified head letter and an empty operation changes no channel. For a send,
conditionally on that choice, append the letter with probability $1-\lambda$
and leave the channel unchanged with probability $\lambda$. Other channels
are unchanged. In particular $\lambda=0$ delivers every send and $\lambda=1$
delivers none. There is no separate step that deletes a queued letter.

## Depends on

- [Control-state reachability with perfect FIFO channels](perfect-channel-reachability.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Christel Baier, S. Purushothaman Iyer and Bengt Jonsson, *Simulating perfect channels with probabilistic lossy channels*, Information and Computation 197 (2005), 22–40. [Authors’ manuscript, 7 June 2004](https://www.it.uu.se/research/docs/fm/apv/publications/files/plcs_detailed.ps), §3, Definitions 3–4, step probabilities and the sufficient condition for a nonzero denominator, pp. 5–6. That condition is imposed here.
