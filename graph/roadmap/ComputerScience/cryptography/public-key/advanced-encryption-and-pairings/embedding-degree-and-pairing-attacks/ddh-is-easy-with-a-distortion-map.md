# A distortion map decides Diffie–Hellman triples

If $P$ has prime order $r$ and $\psi$ is a distortion map for $P$ and a bilinear pairing $e$, then $([a]P,[b]P,[c]P)$ satisfies $c\equiv ab\pmod r$ exactly when $e([a]P,\psi([b]P))=e(P,\psi([c]P))$, so comparing the two pairing values decides whether a triple is a Diffie–Hellman triple.

Let $E$, $r$, $e:E[r]\times E[r]\to\mu_r$ and $P\in E(\mathbb{F}_q)$ of order $r$ be as in the definition of a distortion map, and let $\psi$ be a distortion map with respect to $E,r,e,P$. **Theorem.** For all integers $a,b,c$,

$$
c\equiv ab\pmod r \iff e([a]P,\psi([b]P))=e(P,\psi([c]P)).
$$

Consequently the test $D$ that, given $([a]P,[b]P,[c]P)$, outputs whether the two pairing values agree accepts exactly the Diffie–Hellman triples ($c\equiv ab$). If $\psi$ and $e$ can be evaluated in time polynomial in the size of the input, $D$ runs in polynomial time.

## Depends on

- [Distortion map](distortion-map.md)

## Proof depends on


- [A nontrivial prime-order pairing decides Diffie–Hellman triples](prime-order-pairing-ddh.md)

## Expansion

Apply the [prime-order pairing comparison](prime-order-pairing-ddh.md) to $B(U,V)=e(U,\psi(V))$ on $G=\langle P\rangle$, with values in $\mu_r$. The homomorphism identity $\psi([n]V)=[n]\psi(V)$ for integers $n$ and the bilinearity of $e$ give $B([m]U,[n]V)=B(U,V)^{mn}$. The distortion condition gives $B(P,P)\ne 1$, so $B$ is not identically $1$. In the comparison, the diagonal value $\zeta=B(P,P)$ has order $r$, and the two pairing values are $\zeta^{ab}$ and $\zeta^c$. Their equality is equivalent to $r$ dividing $ab-c$.

For the [DDH advantage](../../elgamal-encryption/ddh-advantage.md) on $G$, sample $a,b$ independently and uniformly from $\mathbb Z/r\mathbb Z$. Set $c=ab$ for a real triple, and sample $c$ independently and uniformly from all $r$ residues for a random triple. The test accepts a real triple with probability $1$ and a random triple with probability $1/r$, since for each $a,b$ exactly one residue $c$ is accepted. The absolute difference of these probabilities is $1-1/r$. If the random sampler instead draws $c$ only from residues other than $ab$, the random-side acceptance probability is $0$.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Section 26.5.2 and Definition 26.6.4.
- D. Boneh and M. Franklin, "Identity-based encryption from the Weil pairing", *SIAM Journal on Computing* 32(3):586–615, 2003, doi:10.1137/S0097539701398521; numbering from the authors' full version, <https://crypto.stanford.edu/~dabo/pubs/papers/bfibe.pdf>, Section 3 ("Decision Diffie-Hellman is Easy", p. 7: $c=ab\bmod q\iff\hat e(P,cP)=\hat e(aP,bP)$) and Section 5.1 (the modified Weil pairing $\hat e(P,Q)=e(P,\varphi(Q))$).
