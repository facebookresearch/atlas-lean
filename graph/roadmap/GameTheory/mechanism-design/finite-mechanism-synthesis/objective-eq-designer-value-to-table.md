# Objective eq designer Value to Table

The single-agent objective equals `designerValue` on `toTable f`, with type weight
`p.weights (fun _ => s)` and contract score
`(∑ o, c.1.weights o * g (fun _ => s) o) + w (fun _ => s) () * c.2 ()`.
The normalized prior `p` weights the lottery-averaged outcome score plus the weighted signed
charge exactly once. This is equality for every real rule and score/charge-weight functions.
