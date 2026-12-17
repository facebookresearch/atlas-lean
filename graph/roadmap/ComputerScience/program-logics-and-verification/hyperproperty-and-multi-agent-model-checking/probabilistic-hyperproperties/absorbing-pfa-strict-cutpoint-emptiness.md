# Strict-cutpoint emptiness for probabilistic automata with an absorbing accepting state

Let $F=(Q,\Sigma,\delta,q_0,q_{\mathrm{acc}})$ have a finite state set $Q$, a finite nonempty alphabet $\Sigma$, and distinct initial and sole accepting states $q_0,q_{\mathrm{acc}}\in Q$. For each $q\in Q$ and $a\in\Sigma$, $\delta(q,a)$ is a distribution on $Q$ with rational entries, written $\delta(q,a,p)$ for $p\in Q$. The accepting state is absorbing: $\delta(q_{\mathrm{acc}},a,q_{\mathrm{acc}})=1$ for every $a\in\Sigma$. For a nonempty word $w=a_1\cdots a_n\in\Sigma^+$, let $\mu_0$ put unit mass at $q_0$ and set $\mu_i(p)=\sum_{q\in Q}\mu_{i-1}(q)\delta(q,a_i,p)$ for $1\le i\le n$. Given $F$ and a rational cutpoint $0<\lambda<1$, strict-cutpoint emptiness asks whether $L_\lambda(F)=\varnothing$, where $L_\lambda(F)$ consists of the nonempty words for which $\mu_n(q_{\mathrm{acc}})>\lambda$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Francesco Pontiggia, Filip Macák, Roman Andriushchenko, Michele Chiari and Milan Češka, "Decentralized Planning Using Probabilistic Hyperproperties", AAMAS 2025, pp. 1688–1697, doi:10.65109/vnon1089, arXiv:2502.13621v1, Appendix A, definition of the input automaton and cutpoint language before the proof of Theorem 3.1.
