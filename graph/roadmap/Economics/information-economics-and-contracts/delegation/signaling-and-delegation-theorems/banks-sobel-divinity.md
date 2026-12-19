# Banks–Sobel divine equilibria

In every finite signaling game a universally divine equilibrium exists; divinity restricts off-path beliefs toward types more willing to deviate, and universal divinity strengthens the intuitive criterion.

**Setting.** A finite signaling game: types $T$ with prior $\pi(t)>0$, messages $M$, responses $A$, payoffs $u(t,m,a)$ and $v(t,m,a)$. Fix a sequential equilibrium with type payoffs $u^*(t)$. For an unsent message $m$, let $BR(m)$ be the set of receiver mixed best responses to some belief about $T$, and

$$
D(t,m)=\{\alpha\in BR(m):u(t,m,\alpha)>u^*(t)\},\qquad D^0(t,m)=\{\alpha\in BR(m):u(t,m,\alpha)=u^*(t)\}.
$$

**Definition (divinity).** Beliefs after $m$ are divine if, whenever $D(t,m)\cup D^0(t,m)\subseteq D(t',m)$, they do not raise the ratio of the probability of $t$ to that of $t'$ above the prior ratio $\pi(t)/\pi(t')$. For an off-path message not equilibrium-dominated for every type, universal divinity iteratively deletes types whose weak-gain response set is covered by other surviving types' strict-gain response sets, using the Banks–Sobel admissible-response deletion rule. If no type could weakly gain from the message for any admissible response, this test imposes no posterior restriction. The criteria are applied iteratively, removing types and recomputing best responses.

**Theorem (Banks and Sobel 1987).**

1. Every finite signaling game has a universally divine sequential equilibrium, hence a divine one.
2. Every universally divine equilibrium outcome satisfies the Cho–Kreps intuitive criterion.

## Expansion

- Show that a strategically stable set of equilibria exists and that its outcomes survive the iterated deletions defining universal divinity.
- Show that a message equilibrium-dominated for $t$ has $D(t,m)\cup D^0(t,m)$ empty, so universal divinity deletes $t$ whenever some type has a nonempty set.
- Conclude the intuitive criterion holds for the remaining beliefs.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Banks and Sobel (1987), Equilibrium Selection in Signaling Games, Econometrica 55, 647–661](https://doi.org/10.2307/1913604)
