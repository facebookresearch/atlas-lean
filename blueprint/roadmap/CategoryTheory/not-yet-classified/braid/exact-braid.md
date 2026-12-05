# Exact Braid

In an abelian category `C`, exact-braid data consists of chains
`A → P → B₁ → A₁ → P₁ → B₂`, `X → Q → B₁ → X₁ → Q₁ → B₂`, and
`A → X → R → A₁ → X₁`. They are exact respectively at `B₁,A₁,P₁`,
at `Q,B₁,X₁`, and at `X,R,A₁`.

The comparison maps `pQ : P → Q`, `qR : Q → R`, and `pQ₁ : P₁ → Q₁`
satisfy `pQ ≫ qR = 0` and these seven equations:

* `aP ≫ pQ = ax ≫ xQ`;
* `pQ ≫ qB = pB`;
* `xQ ≫ qR = xR`;
* `qR ≫ rA = qB ≫ bA`;
* `bA ≫ aX = bX`;
* `aP₁ ≫ pQ₁ = aX ≫ xQ₁`;
* `pQ₁ ≫ qB₂ = pB₂`.
