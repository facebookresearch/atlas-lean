# Lipman–Seppi robust inference with partial provability

When several informed parties with conflicting interests speak in turn, little hard evidence is needed: a receiver who draws robust inferences from unrefuted claims learns the state in every equilibrium.

**Setting.** A finite state set $\Theta$ observed by senders $1,\dots,n$, who speak publicly in a fixed order. Each message consists of a claim and, optionally, proof of an event in the family $\mathcal E_i(\theta)$ of events sender $i$ can prove in state $\theta$, each containing $\theta$. The receiver then acts; sender preferences over the receiver's final belief are common knowledge.

**Definition (refutability and robust inference).** Provability satisfies refutability if, for every true $\theta$ and claimed $\theta'\ne\theta$, some sender who strictly prefers the receiver to believe $\theta$ rather than $\theta'$ in state $\theta$, and who speaks after the claim, can prove an event $E\in\mathcal E_i(\theta)$ with $\theta'\notin E$. Inference is robust if, after any history, the receiver's belief is supported on states consistent with all proofs and in which no sender with an incentive to refute the surviving claims failed to do so.

**Theorem (Lipman and Seppi 1995).** Under refutability, every equilibrium with robust inference is fully revealing.

## Expansion

- Show robust beliefs are well defined and nonempty because the true state is never refuted.
- Any false surviving claim would be refuted by an interested later speaker, contradicting optimality.
- Hence the receiver's belief after any equilibrium history is a point mass on the true state.

## Depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Proof depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Sources

- [Lipman, B. and Seppi, D. (1995). Robust Inference in Communication Games with Partial Provability. Journal of Economic Theory 66, 370–405](https://doi.org/10.1006/jeth.1995.1046)
