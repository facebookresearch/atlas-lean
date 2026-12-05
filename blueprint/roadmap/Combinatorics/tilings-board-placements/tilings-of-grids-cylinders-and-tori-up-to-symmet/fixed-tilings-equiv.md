# Tilings fixed by an involution via orbit representatives

Let $\alpha$ be a type of
cells with decidable equality and let $T$ be a type of tile designs. Let
$\varphi : \alpha \to \alpha$ and a permutation $\sigma$ of $T$ both be involutions. Let
$p$ be a decidable predicate on $\alpha$ with $\neg p(c)$ when $\varphi(c)=c$ and
$p(\varphi(c)) \iff \neg p(c)$ when $\varphi(c)\ne c$. Restriction gives a bijection

$$\{F : \alpha \to T \mid \forall c,\, F(\varphi(c))=\sigma(F(c))\} \simeq
(\{c \mid p(c)\} \to T) \times (\{c \mid \varphi(c)=c\} \to \{d \mid \sigma(d)=d\}).$$
