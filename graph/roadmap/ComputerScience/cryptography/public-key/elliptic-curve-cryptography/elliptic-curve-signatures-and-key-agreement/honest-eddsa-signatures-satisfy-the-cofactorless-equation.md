# An honest EdDSA signature satisfies the cofactorless equation

If $(R,S)$ is the EdDSA signature of $M$ under a secret key with scalar $s$ and public key $A=[s]B$, then $[S]B=R+[h]A$, where $h$ is the challenge hash of the signature.

**Theorem.** Fix EdDSA parameters as on the [EdDSA](eddsa.md) page. Let $k$ be a secret key, $s$ its scalar and $A=[s]B$, and let $M$ be a message. Let $r$, $R=[r]B$, $h=H(\mathrm{ENC}(R)\,\|\,\mathrm{ENC}(A)\,\|\,\mathrm{PH}(M))$ and $S=(r+hs)\bmod L$ be the quantities computed when signing $M$ under $k$. Then

$$
[S]B=R+[h]A\quad\text{in }E .
$$

## Depends on

- [EdDSA](eddsa.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2 (p. 7), for the original EdDSA, which in the notation of the EdDSA page has $p\equiv1\pmod 4$, $a=-1$, $c=3$, $n=b-2$ and $\mathrm{PH}$ the identity, and requires $b\ge10$ and $2^{b-4}<L<2^{b-3}$: multiplying $B$ by $S=(r+H(R,A,M)a)\bmod\ell$, where $a$ is the secret scalar, and using $\ell B=0$ gives $SB=R+H(R,A,M)A$.
- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Cofactorless verification" (p. 3): the signature of a message passes cofactorless verification.
