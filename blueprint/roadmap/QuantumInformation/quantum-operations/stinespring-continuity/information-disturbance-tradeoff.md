# The information–disturbance tradeoff

For a finite-dimensional complex channel Φ and a complementary channel Φ^c,
let ε_rec=inf_R||RΦ−id||_diamond and ε_env=inf_σ||Φ^c−C_σ||_diamond, where R ranges over
decoding CPTP maps and C_σ(X)=Tr(X)σ over constant channels. Then ε_rec²/4≤ε_env≤2√ε_rec.

## Proof sketch

Apply Stinespring continuity to a decoded channel versus the identity, and to the
complementary branch versus a constant channel. Optimize both the decoder and the
constant environment state; a bound for arbitrary fixed σ would be false when Φ is the
identity.

## Depends on

- [Complementary channels](../complementary-channel.md)
- [Diamond norm of a finite-dimensional linear map](../channel-norms/diamond-norm.md)

## Proof depends on

- [Continuity of Stinespring representations](continuity-of-stinespring-isometries.md)

## Sources

- Dennis Kretschmann, Dirk Schlingemann and Reinhard F. Werner, The Information-Disturbance Tradeoff and the Continuity of Stinespring’s Representation, IEEE Transactions on Information Theory 54(4) (2008), 1708–1717 — [checked edition](https://doi.org/10.1109/TIT.2008.917696), Theorem 3 and proof, equations 32–38, author-copy pp.9–11.
