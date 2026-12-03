# Univariate multiplicity code

Over the prime field $\mathbb{F}_p$, the order-$s$ encoder
maps the polynomials of degree less than $k$ linearly into $(\mathbb{F}_p^s)^n$. For the points
$\alpha_i$ it sends $f$ to the blocks $(f^{(j)}(\alpha_i))_{0 \le j < s}$, where $f^{(j)}$ is the
$j$-fold ordinary derivative and $f^{(0)}=f$. The code is the range of this map. No distinctness
or size condition is needed to define the encoder, and a zero length or order gives empty words
or blocks, respectively. See Kopparty, *List-Decoding Multiplicity Codes*, Definition 2.4,
p. 157, for the Hasse-derivative construction on the whole field.
