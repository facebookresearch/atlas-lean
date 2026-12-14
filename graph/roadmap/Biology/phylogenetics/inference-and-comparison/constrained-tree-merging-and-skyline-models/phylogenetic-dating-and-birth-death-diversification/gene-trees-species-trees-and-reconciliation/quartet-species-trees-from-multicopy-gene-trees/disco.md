# Disco

Postorder DISCO on a rooted, tagged gene tree. At a vertex tagged as a duplication it keeps the
retained tree of the child whose retained tree has more distinct species and detaches the other
child's retained tree; `tie g = true` detaches the left one when the distinct-species counts are
equal. At a speciation vertex it joins the two retained trees under a speciation vertex. It returns
the retained tree and every detached clade.
