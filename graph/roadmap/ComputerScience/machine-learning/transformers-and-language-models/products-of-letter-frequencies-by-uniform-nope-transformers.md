# Products of letter frequencies by uniform NoPE transformers

Let $\Sigma = \{a_1, \dots, a_m\}$, let $\ell \ge 1$ and let $i_1, \dots, i_\ell \in \{0, 1, \dots, m\}$. For a word $w \in \Sigma^*$ put $x_0 = 1$, for the end marker, and $x_i = |w|_{a_i}$ for $1 \le i \le m$. There is a transformer $T$ with no positional encoding and exactly $\ell$ layers, all uniform averaging-hard-attention layers, such that for every $w \in \Sigma^*$

$$f_T(w) = \frac{x_{i_1} x_{i_2} \cdots x_{i_\ell}}{(|w| + 1)^\ell}.$$

Its input embedding sends $a_i$ to the unit vector $e_i$ of $\mathbb{Q}^{m+1}$, the end marker being $a_0$. The first attention computes the frequencies $x_i/(|w|+1)$. To multiply a value $y \in [0, 1]$ that is the same at all positions by $x_i/(|w|+1)$, a ReLU network forms $\max(0, y - (1 - u))$, which is $u \cdot y$ for $u \in \{0, 1\}$ the $i$-th component of the embedding, and the next uniform attention averages it over all positions.

The source's Lemma A.3 states the result for a monomial $\alpha X_{i_1} \cdots X_{i_\ell}$ with any integer coefficient $\alpha$ and ends its Step III by multiplying by $\alpha$. That step cannot produce a negative value: every ReLU node computes $\max(0, \cdot)$ and every layer outputs $N(\vec x_i, \vec a_i)$, so $f_T(w) \ge 0$ for every transformer $T$. The lemma's statement also divides by $|w|^\ell$, while its proof, which this page follows, divides by $(|w| + 1)^\ell$, the length of the input with the end marker.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.1, Lemma A.3 and its proof, Steps I–III, printed pp. 14–15, the monomial $X_{i_1} \cdots X_{i_\ell}$ with coefficient $1$ (Step III before its final multiplication by the coefficient).
