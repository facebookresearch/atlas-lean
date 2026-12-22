# Queue-content encoding for a single-consuming queue machine

Fix a finite nonempty alphabet $\Gamma$, used as the session label set, and distinct recursion variables $t$ and $z$. Let $\Gamma^*$ denote the finite words over $\Gamma$, with empty word $\varepsilon$. Define the fallback type

$$
D=\mu t.\,\mathbin{\&}\{a:\mathbin{\&}\{b:\oplus\{c:t\}_{c\in\Gamma}\}_{b\in\Gamma}\}_{a\in\Gamma}.
$$

The session type $G(w)$ for a queue word $w\in\Gamma^*$ is defined by

$$
G(\varepsilon)=\mu z.\,\oplus\{a:\mathbin{\&}\{b:R_{a,b}\}_{b\in\Gamma}\}_{a\in\Gamma},
$$

where $R_{a,b}$ is the variable $z$ when $a=b$ and the closed type $D$ otherwise. For $w=au$ with $a\in\Gamma$ and $u\in\Gamma^*$, set $G(au)=\mathbin{\&}\{b:K_b\}_{b\in\Gamma}$, where $K_a=G(u)$ and $K_b=D$ for $b\ne a$.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between decidability and undecidability of asynchronous session subtyping", Theoretical Computer Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3, Definition 4.9 and Figure 4(b).
