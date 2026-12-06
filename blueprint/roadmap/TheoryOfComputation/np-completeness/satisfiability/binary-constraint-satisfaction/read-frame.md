# Reading one frame

At a label running `Block.read a b`, with $a$ holding a frame with
payload $p$ followed by $r$ and $b$ empty, the machine reaches the good label in exactly
$|p| + 1$ steps, with $a$ holding $r$, $b$ holding $p$ reversed, and every other stack kept.
