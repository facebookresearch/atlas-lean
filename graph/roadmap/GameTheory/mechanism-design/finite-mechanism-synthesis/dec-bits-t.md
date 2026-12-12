# Dec Bits T

Decode the code of a bit list. Each step reads one symbol pair and charges one tick: `0 b`
appends `b`, and `1 1` ends the code. A failing probe also charges one tick: on empty input, on a
single remaining bit, or on the pair `1 0`, the decoder fails.
