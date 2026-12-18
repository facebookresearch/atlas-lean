# Bit size of an integer

`‖x‖ = 1 + ⌈log₂(|x| + 1)⌉`: one sign bit plus the binary length
of `|x|`, so `‖0‖ = 1`. Here `Nat.clog 2 k` is `⌈log₂ k⌉`. See Ben-Amram and Genaim, §2.1, and
Schrijver, §2.1.
