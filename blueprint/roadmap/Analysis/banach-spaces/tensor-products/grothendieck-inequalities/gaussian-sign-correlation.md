# Gaussian sign correlations

For unit vectors x,y in a real Hilbert space and the centered isonormal Gaussian process
G with covariance $E[G(x)G(y)]=\langle x,y\rangle$,
$E[\operatorname{sign}G(x)\operatorname{sign}G(y)]=(2/\pi)\arcsin\langle x,y\rangle$.

## Proof sketch

For correlation t strictly between−1 and 1, represent the pair as X=G1 and
Y=tG1+sqrt(1−t²)G2 with independent standard normals. Write t=cos(theta),0<theta<pi. The
joint density of G1,G2 is radial, so its polar angle is uniform. The two signs differ in
sectors of total angle2theta, giving expectation1−2theta/pi=(2/pi)arcsin(t). For t=±1,
zero variance of Y∓X gives Y=±X almost surely, which proves the two endpoint cases.
Normal variables vanish with probability zero, so their sign-at-zero convention is
immaterial.

## Depends on

- [Real and complex Hilbert spaces](../../../hilbert-spaces/hilbert-space.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), equations (3.16)–(3.17), author p. 13.
