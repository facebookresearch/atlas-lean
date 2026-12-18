# Default value of a function extension outside the range

Let $f \colon \alpha \to \beta$, $g \colon \alpha \to \gamma$, and $e' \colon \beta \to \gamma$
be functions. The extension of $g$ along $f$ with default $e'$ maps each $b \in \beta$ to
$g(a)$ for a chosen preimage $a \in f^{-1}(b)$ when one exists, and to $e'(b)$ otherwise; in
particular, if $b \in \beta$ does not lie in the image of $f$, the extension evaluates to $e'(b)$
at $b$.
