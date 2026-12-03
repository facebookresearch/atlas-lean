# The information–disturbance tradeoff

For a finite-dimensional complex channelΦ and a complementary channelΦ^c,
letε_rec=inf_R||RΦ−id||_diamond andε_env=inf_σ||Φ^c−C_σ||_diamond, whereR ranges over
decodingCPTP maps andC_σ(X)=Tr(X)σ over constant channels. Then ε_rec²/4≤ε_env≤2√ε_rec.

## Proof sketch

ApplyStinespring continuity to a decoded channel versus the identity, and to the
complementary branch versus a constant channel. Optimize both the decoder and the
constant environment state; a bound for arbitrary fixedσ would be false whenΦ is the
identity.

## Depends on

- [Complementary channels](../complementary-channel.md)
- [Diamond norm of a finite-dimensional linear map](../channel-norms/diamond-norm.md)

## Proof depends on

- [Continuity of Stinespring representations](continuity-of-stinespring-isometries.md)

## Sources

- Dennis Kretschmann, Dirk Schlingemann and Reinhard F. Werner, The Information-Disturbance Tradeoff and the Continuity of Stinespring’s Representation, IEEE Transactions on Information Theory54(4) (2008), 1708–1717 — [checked edition](https://doi.org/10.1109/TIT.2008.917696), Theorem3 and proof, equations32–38, author-copy pp.9–11.
