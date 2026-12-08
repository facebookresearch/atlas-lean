# The root of a PCP tree countermodel has finite height

Fix $(\Gamma_P,\varphi_P)$ and $\mathsf A$ as in §3. Let $M=(W,R,e)$ be a safe $A$-Kripke model, $A\in\mathsf A$, whose frame is a directed tree rooted at $u$, with $M\models\Gamma_P$ and $e(u,\varphi_P)<1$. Then $u$ has finite height: the lengths, counted in edges, of all finite accessibility paths starting at $u$ are bounded in $\mathbb N$.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Rooted tree frame](rooted-tree-frame.md)

## Proof depends on

- [The PCP parameter is constant on a rooted countermodel](constant-z.md)

## Expansion

Isolate the bound $e(u,x)\le a^n$ for paths of length $n$, where $a$ is the common value of $z$. The proof uses (1) and (3) and the powers contributed by the digits; spell out the input convention that makes this bound hold. Then use weak saturation and the failure of $\varphi_P$ at $u$.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §2, Definition 2.5 (p. 1584); §3, Lemma 3.4 (p. 1588).
