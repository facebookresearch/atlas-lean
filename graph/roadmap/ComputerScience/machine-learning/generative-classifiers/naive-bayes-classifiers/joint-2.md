# Joint mass kernel of a class and a document

For a multinomial naive Bayes model with prior
weights $\pi_c$ and word distributions $p_c$ on a finite vocabulary $W$, the joint mass kernel of
class $c$ and a document with word counts $x : W \to \mathbb{N}$ is $\pi_c \prod_w p_c(w)^{x(w)}$;
it omits the document's multinomial coefficient.
