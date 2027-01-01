# Enriched naturality and ordinary naturality

Let $V$ be monoidal with locally small underlying category $V_0$, unit $I$ and unitors
$l,r$. Let $F,G:A\to B$ be $V$-functors between $V$-categories, and for each object
$x$ of $A$ take a map $\alpha_x:I\to B(Fx,Gx)$ in $V_0$.

The family is **$V$-natural** if for every $x,y$, putting $H=A(x,y)$, the following
maps $H\to B(Fx,Gy)$ are equal. Here $m$ is composition in $B$ with the first arrow
first, and $F_{xy},G_{xy}$ are the maps on hom-objects:

$$
m\circ(F_{xy}\otimes\alpha_y)\circ r_H^{-1}
=
m\circ(\alpha_x\otimes G_{xy})\circ l_H^{-1}.
$$

If the family is $V$-natural, these same components give an ordinary natural
transformation $F_0\Rightarrow G_0$. Conversely, if $V_0(I,-)$ is faithful, ordinary
naturality suffices for $V$-naturality. Faithfulness here means that parallel maps
$u,v:X\to Y$ in $V_0$ are equal whenever $u\circ f=v\circ f$ for every $f:I\to X$.

## Depends on

- [Enriched category](../categories-enriched-in-a-monoidal-category/statement.md)
- [Enriched functor](enriched-functor.md)
- [Underlying ordinary category](underlying-category.md)
- [Underlying ordinary functor](underlying-functor.md)
- [Ordinary transformation between underlying functors](ordinary-transformation.md)

## Proof depends on

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.2, (1.7), with
  tensor arguments in order of application here; §1.3, pp. 10–11, after (1.13).
