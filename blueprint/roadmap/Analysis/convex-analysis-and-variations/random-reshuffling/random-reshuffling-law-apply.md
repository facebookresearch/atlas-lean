# Mass of a prescribed reshuffling outcome

An order history `π`, sequence of starts `xs`
and family of prefixes `ys` have joint mass `1 / (n!)^T` if `xs 0 = x₀`, every `ys t` is the
prescribed-order trace from `xs t.castSucc` along `π t`, and `xs t.succ = ys t (Fin.last n)` at each
`t : Fin T`. All other outcomes have mass zero. For `T = 0` the consistency checks quantify over
no epochs, and the mass is `1` exactly at the prescribed initial point.
