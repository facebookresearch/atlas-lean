# Random Strotz representations are unique up to ordinal equivalence

*Setting.* Let $Z$ be a finite set of $K$ prizes, $\Delta(Z)$ the set of lotteries on $Z$, and $X$ the set of menus, the compact nonempty subsets of $\Delta(Z)$; $\succsim$ is a preference on $X$ with $x \succ y$ for some menus. An *expected-utility (EU) function* is a $w : \Delta(Z) \to \mathbb R$ with

$$w(\lambda\alpha + (1-\lambda)\beta) = \lambda w(\alpha) + (1-\lambda) w(\beta)$$

for $\lambda \in [0,1]$; EU functions are identified with $\mathbb R^K$ (with its Borel $\sigma$-algebra), an EU function is *trivial* if it is a scalar multiple of the vector of ones, and a measure on $\mathbb R^K$ is *nontrivial* if it gives the trivial EU functions measure zero. For an EU function $w$ and a menu $x$,

$$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}.$$

A *random Strotz representation* of $\succsim$ is a pair $(u, \mu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\mu$ on $\mathbb R^K$ such that

$$V_{RS}(x) = \int_{\mathbb R^K} \max_{\beta \in B_w(x)} u(\beta)\, \mu(dw)$$

represents $\succsim$.

For a Borel set $E \subseteq \mathbb R^K$ let

$$\mathcal B(E) = \{w \in \mathbb R^K : aw + b\mathbf 1 \in E \text{ for some } a > 0,\ b \in \mathbb R\},$$

the EU functions representing the same preference over lotteries as some member of $E$. Measures $\mu, \bar\mu$ on $\mathbb R^K$ are *ordinally equivalent* if $\mu(\mathcal B(E)) = \bar\mu(\mathcal B(E))$ for every Borel $E$.

**Theorem.** If $(u, \mu)$ and $(\bar u, \bar\mu)$ are random Strotz representations of the same preference, then $\bar u = a u + b\mathbf 1$ for some $a > 0$, $b \in \mathbb R$, and $\mu$ and $\bar\mu$ are ordinally equivalent.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (Appendix B, pp. 1289–1295) runs as follows.

- Normalize to the sphere $W = \{w : w \cdot \mathbf 1 = 0,\ w \cdot w = 1\}$ and write $w = v\sqrt{1-A^2} + Au$ with $v \perp u$ (Lemmas 1–2).
- Lemma 3 characterizes the order "closer to $u$". Its proof, in the official Supplemental Material via Lemma S1, separates a point from a closed convex cone in $\mathbb R^K$ and then perturbs the separating lotteries.
- Lemma 4 characterizes the closed sets closed under that order as $W(A^*)$ with $A^*$ lower semicontinuous.
- Lemma 5 builds menus $x_n$ and scalars $\varepsilon_n$, independent of $\mu$, with $V(x_n)/\varepsilon_n \to \mu(W(A^*))$.
- Every menu is indifferent to the singleton of its expected choice. So the two value functions agree once $u = \bar u$, the measures agree on that π-system, and Dynkin's π–λ theorem and Borel regularity extend the agreement.

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 4, the definition of ordinal equivalence and Theorem 3 (pp. 1282–1283), and the Appendix (proof of Theorem 3); Supplement to "Costly self-control and random self-indulgence", *Econometrica* Supplementary Material (2012), Lemma 3 and Lemma S1.
    - The source writes $a \in \mathbb R_+$ in $\mathcal B(E)$; the page takes $a > 0$. For nontrivial measures the two give the same ordinal-equivalence relation:
        - With $a = 0$ the condition reads $b\mathbf 1 \in E$, which does not involve $w$. So the $\mathbb R_+$ version of $\mathcal B(E)$ is all of $\mathbb R^K$ when $E$ contains a trivial function, and otherwise equals the $a > 0$ version.
        - In the first case both nontrivial measures give it measure $1$. In the second the two sets agree.
        - Conversely, write $T$ for the trivial functions, which have measure $0$ under both measures. Then

            $$\mathcal B_{>0}(E) = \mathcal B_{>0}(E \setminus T) \cup \mathcal B_{>0}(E \cap T)$$

            with $\mathcal B_{>0}(E \cap T) \subseteq T$, and the two versions of $\mathcal B(E \setminus T)$ coincide. So equality of the measures of the sets transfers in both directions.

        - So $a > 0$ is an equivalent restatement under the page's nontriviality hypothesis, not a correction.
