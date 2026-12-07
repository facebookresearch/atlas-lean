# Forward extension by a list of characters

For a query start `b`, extend an occurrence list
`O` of a pattern that ends at the query position `e` by the characters of `cs` in turn with
`extendForward`, with the pattern length `e - b` at each step, while the extension is nonempty; a
character whose extension is empty stops the extension and is not applied. The result is the final
end and occurrence list.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2
